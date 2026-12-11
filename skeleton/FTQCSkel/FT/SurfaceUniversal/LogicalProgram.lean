/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.SurfaceUniversal.Instrument

/-!
# Lattice-surgery programs on logical qubits and the compilation of Clifford + `T` words

The operations that lattice surgery performs on a register of surface-code patches act on the
logical qubits as: joint `Z̄ Z̄` and `X̄ X̄` parity measurements, single-patch `Z̄` and `X̄`
measurements, the logical Hadamard, and the reset of a patch to `|0⟩`, `|+⟩`, the magic state
`|T⟩` or the state `|Y⟩`. `LInstr.kraus` is the Kraus family of each of them, indexed by one
recorded bit. A program is a list of instructions, each guarded by a function of the earlier
records (`GInstr`); `progOp` is the operator of step `t` for a word of records and `progLaw` the
law of an output read from the records.

The target `exists_program` is the compilation of the words over `{H, T, T†, CNOT}`: the `T`
gate by teleportation from `|T⟩` with the phase-gate correction by teleportation from `|Y⟩`
guarded by the measured parity, the `CNOT` by `Z̄ Z̄` and `X̄ X̄` measurements with an ancilla
in `|+⟩`, Pauli corrections kept in the classical frame of the output.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
Sections 17.3.2 to 17.3.5 (lattice surgery, magic state injection, Protocol 17.7).
-/

open Finset Matrix

namespace SurfaceComputation

/-- The states to which a logical qubit can be reset. -/
inductive PrepState where
  /-- The state `|0⟩`. -/
  | zero
  /-- The state `|+⟩`. -/
  | plus
  /-- The magic state `|T⟩ = R_{π/8} |+⟩`. -/
  | magicT
  /-- The state `|Y⟩ = R_{π/4} |+⟩`. -/
  | stateY

/-- The single-qubit state `|Y⟩ = R_{π/4} |+⟩`, the `+1` eigenstate of `Y` up to a phase. -/
noncomputable def ketY : F2 → ℂ := Qubit.rot (Real.pi / 4) *ᵥ GateTeleportation.ketPlus

/-- The vector of a state of `PrepState`. -/
noncomputable def PrepState.vec : PrepState → F2 → ℂ
  | .zero => GateTeleportation.ketZero
  | .plus => GateTeleportation.ketPlus
  | .magicT => GateTeleportation.magicStateT
  | .stateY => ketY

/-- The instructions of a lattice-surgery program on the logical qubits `κ`. -/
inductive LInstr (κ : Type) where
  /-- Nothing is done. -/
  | skip
  /-- The logical Hadamard gate on `i`. -/
  | had (i : κ)
  /-- The measurement of `Z_i Z_j`. -/
  | mzz (i j : κ)
  /-- The measurement of `X_i X_j`. -/
  | mxx (i j : κ)
  /-- The measurement of `Z_i`. -/
  | mz (i : κ)
  /-- The measurement of `X_i`. -/
  | mx (i : κ)
  /-- The reset of `i` to the state `s`: `i` is measured in the `Z` basis and prepared in `s`. -/
  | prep (i : κ) (s : PrepState)

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The projector onto the basis states `u` with `∑ k, v k * u k = b`: the outcome `b` of the
measurement of the `Z`-type Pauli operator with support `v`. -/
noncomputable def zProj (v : κ → F2) (b : F2) : Matrix (κ → F2) (κ → F2) ℂ :=
  Matrix.diagonal fun u => if ∑ k, v k * u k = b then 1 else 0

/-- The `X`-type Pauli operator with support `w`: the basis state `v` is sent to `v + w`. -/
def flipOp (w : κ → F2) : Matrix (κ → F2) (κ → F2) ℂ :=
  fun u v => if u = v + w then 1 else 0

/-- The projector of the outcome `b` of the measurement of the `X`-type Pauli operator with
support `w`. -/
noncomputable def xProj (w : κ → F2) (b : F2) : Matrix (κ → F2) (κ → F2) ℂ :=
  (2 : ℂ)⁻¹ • (1 + (-1 : ℂ) ^ b.val • flipOp w)

/-- The reset of qubit `i` to the state `φ` after the outcome `b` of its `Z` measurement: the
operator `|φ⟩⟨b|` on qubit `i`. -/
def resetOp (i : κ) (φ : F2 → ℂ) (b : F2) : Matrix (κ → F2) (κ → F2) ℂ :=
  fun u v => φ (u i) * if v i = b ∧ ∀ k, k ≠ i → u k = v k then 1 else 0

/-- **The Kraus family of an instruction**, indexed by its recorded bit. An instruction without
outcome records `0`. -/
noncomputable def LInstr.kraus : LInstr κ → F2 → Matrix (κ → F2) (κ → F2) ℂ
  | .skip, b => if b = 0 then 1 else 0
  | .had i, b => if b = 0 then Clifford.hadamard i else 0
  | .mzz i j, b => zProj (Pi.single i 1 + Pi.single j 1) b
  | .mxx i j, b => xProj (Pi.single i 1 + Pi.single j 1) b
  | .mz i, b => zProj (Pi.single i 1) b
  | .mx i, b => xProj (Pi.single i 1) b
  | .prep i s, b => resetOp i s.vec b

/-- A sum over the two values of a bit. -/
theorem sum_F2 {M : Type*} [AddCommMonoid M] (f : F2 → M) : ∑ b : F2, f b = f 0 + f 1 :=
  Fin.sum_univ_two f

/-- The zero vector has squared norm zero. -/
@[simp] theorem vecNormSq_zero {V : Type*} [Fintype V] : vecNormSq (0 : V → ℂ) = 0 := by
  simp [vecNormSq]

/-- The squared norm of a vector as the pairing of the vector with itself. -/
theorem vecNormSq_eq_dotProduct {V : Type*} [Fintype V] (ψ : V → ℂ) :
    (vecNormSq ψ : ℂ) = star ψ ⬝ᵥ ψ := by
  simp [vecNormSq, dotProduct, Complex.normSq_eq_conj_mul_self]

/-- A unitary matrix preserves the squared norm of a vector. -/
theorem vecNormSq_mulVec_of_mem_unitaryGroup {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℂ} (hM : M ∈ Matrix.unitaryGroup V ℂ) (ψ : V → ℂ) :
    vecNormSq (M *ᵥ ψ) = vecNormSq ψ := by
  apply Complex.ofReal_injective
  rw [vecNormSq_eq_dotProduct, vecNormSq_eq_dotProduct, star_mulVec, ← dotProduct_mulVec,
    mulVec_mulVec, ← star_eq_conjTranspose, (Matrix.mem_unitaryGroup_iff').mp hM, one_mulVec]

/-- The action of the projector `zProj v b`: multiplication by the indicator of the outcome. -/
theorem zProj_mulVec (v : κ → F2) (b : F2) (ψ : (κ → F2) → ℂ) (u : κ → F2) :
    (zProj v b *ᵥ ψ) u = (if ∑ k, v k * u k = b then 1 else 0) * ψ u := by
  rw [zProj, mulVec_diagonal]

/-- The action of the `X`-type Pauli operator `flipOp w`: translation of the argument by `w`. -/
theorem flipOp_mulVec (w : κ → F2) (ψ : (κ → F2) → ℂ) (u : κ → F2) :
    (flipOp w *ᵥ ψ) u = ψ (u + w) := by
  simp only [mulVec, dotProduct, flipOp]
  rw [Finset.sum_eq_single (u + w)]
  · simp [add_assoc, F2.vec_add_self]
  · intro v _ hv
    have h : u ≠ v + w := fun h => hv (by rw [h, add_assoc, F2.vec_add_self, add_zero])
    simp [h]
  · simp

/-- The action of the projector `xProj w b`. -/
theorem xProj_mulVec (w : κ → F2) (b : F2) (ψ : (κ → F2) → ℂ) (u : κ → F2) :
    (xProj w b *ᵥ ψ) u = 2⁻¹ * (ψ u + (-1 : ℂ) ^ b.val * ψ (u + w)) := by
  simp only [xProj, smul_mulVec, add_mulVec, one_mulVec, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul, flipOp_mulVec]

/-- The action of the reset `resetOp i φ b`. -/
theorem resetOp_mulVec (i : κ) (φ : F2 → ℂ) (b : F2) (ψ : (κ → F2) → ℂ) (u : κ → F2) :
    (resetOp i φ b *ᵥ ψ) u = φ (u i) * ψ (Function.update u i b) := by
  simp only [mulVec, dotProduct, resetOp]
  rw [Finset.sum_eq_single (Function.update u i b)]
  · split_ifs with h
    · rw [mul_one]
    · exact absurd ⟨by simp, fun k hk => by simp [hk]⟩ h
  · intro v _ hv
    split_ifs with h
    · exact absurd (funext fun k => by
        by_cases hk : k = i
        · subst hk; simp [h.1]
        · simp [hk, h.2 k hk]) hv
    · rw [mul_zero, zero_mul]
  · simp

/-- The squared norm of `R_θ |+⟩` is one. -/
theorem vecNormSq_rot_ketPlus (θ : ℝ) :
    vecNormSq (Qubit.rot θ *ᵥ GateTeleportation.ketPlus) = 1 := by
  rw [vecNormSq_mulVec_of_mem_unitaryGroup]
  · simp only [vecNormSq, GateTeleportation.ketPlus, sum_F2, Complex.normSq_inv,
      Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  · rw [Matrix.mem_unitaryGroup_iff', MagicRealize.rot_eq_diagonal, star_eq_conjTranspose,
      diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext a
    rw [Pi.star_apply, MagicRealize.star_rf]
    rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
      simp only [MagicRealize.rf_zero, MagicRealize.rf_one, ← Complex.exp_add] <;>
      simp

/-- Every state of `PrepState` is a unit vector. -/
theorem PrepState.vecNormSq_vec (s : PrepState) : vecNormSq s.vec = 1 := by
  cases s with
  | zero => simp [PrepState.vec, vecNormSq, GateTeleportation.ketZero, sum_F2]
  | plus =>
    simp only [PrepState.vec, vecNormSq, GateTeleportation.ketPlus, sum_F2, Complex.normSq_inv,
      Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  | magicT => exact vecNormSq_rot_ketPlus _
  | stateY => exact vecNormSq_rot_ketPlus _

/-- The two outcomes of the measurement of a `Z`-type Pauli operator form a complete family. -/
theorem sum_vecNormSq_zProj (v : κ → F2) (ψ : (κ → F2) → ℂ) :
    ∑ b, vecNormSq (zProj v b *ᵥ ψ) = vecNormSq ψ := by
  simp only [vecNormSq, zProj_mulVec]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp [ite_mul, apply_ite Complex.normSq]

/-- The two outcomes of the measurement of an `X`-type Pauli operator form a complete family. -/
theorem sum_vecNormSq_xProj (w : κ → F2) (ψ : (κ → F2) → ℂ) :
    ∑ b, vecNormSq (xProj w b *ᵥ ψ) = vecNormSq ψ := by
  have hw : ∑ u, Complex.normSq (ψ (u + w)) = ∑ u, Complex.normSq (ψ u) :=
    Fintype.sum_equiv (Equiv.addRight w) _ _ fun _ => rfl
  simp only [vecNormSq, xProj_mulVec, sum_F2, ← Finset.sum_add_distrib]
  calc _ = ∑ u, (2⁻¹ * Complex.normSq (ψ u) + 2⁻¹ * Complex.normSq (ψ (u + w))) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        simp only [ZMod.val_zero, pow_zero, one_mul, ZMod.val_one, pow_one, neg_one_mul,
          Complex.normSq_mul, Complex.normSq_add, Complex.normSq_inv, Complex.normSq_neg,
          map_neg, mul_neg, Complex.neg_re]
        norm_num
        ring
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw]; ring

/-- The reset to a unit vector, with the outcome of the `Z` measurement of the reset qubit, is a
complete family. -/
theorem sum_vecNormSq_resetOp (i : κ) {φ : F2 → ℂ} (hφ : vecNormSq φ = 1)
    (ψ : (κ → F2) → ℂ) :
    ∑ b, vecNormSq (resetOp i φ b *ᵥ ψ) = vecNormSq ψ := by
  let e : (κ → F2) × F2 ≃ (κ → F2) × F2 :=
    { toFun := fun p => (Function.update p.1 i p.2, p.1 i)
      invFun := fun p => (Function.update p.1 i p.2, p.1 i)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  simp only [vecNormSq, resetOp_mulVec, Complex.normSq_mul]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type', ← Fintype.sum_equiv e
    (fun p => Complex.normSq (φ p.2) * Complex.normSq (ψ p.1)) _ fun p => by simp [e],
    Fintype.sum_prod_type]
  simp only [← Finset.sum_mul]
  simp only [show ∑ c, Complex.normSq (φ c) = 1 from hφ, one_mul]

/-- **The Kraus family of every instruction is complete**: the squared norms of the two branches
add up to the squared norm of the state. -/
theorem LInstr.sum_vecNormSq_kraus (I : LInstr κ) (ψ : (κ → F2) → ℂ) :
    ∑ b, vecNormSq (I.kraus b *ᵥ ψ) = vecNormSq ψ := by
  cases I with
  | skip => simp [LInstr.kraus, sum_F2]
  | had i =>
    simpa [LInstr.kraus, sum_F2] using
      vecNormSq_mulVec_of_mem_unitaryGroup (Clifford.hadamard_mem_unitaryGroup i) ψ
  | mzz i j => exact sum_vecNormSq_zProj _ ψ
  | mxx i j => exact sum_vecNormSq_xProj _ ψ
  | mz i => exact sum_vecNormSq_zProj _ ψ
  | mx i => exact sum_vecNormSq_xProj _ ψ
  | prep i s => exact sum_vecNormSq_resetOp i s.vecNormSq_vec ψ

/-- An instruction with a guard: the instruction is executed if the guard holds on the earlier
records (step `s` recorded the bit at position `s`), and skipped otherwise. -/
structure GInstr (κ : Type) where
  /-- The guard, a function of the earlier records. -/
  guard : (ℕ → F2) → Bool
  /-- The instruction. -/
  instr : LInstr κ

/-- The records before step `t`, continued by zero. -/
def pastRec {n : ℕ} (t : Fin n) (l : Fin n → F2) : ℕ → F2 :=
  fun s => if h : s < t.val then l ⟨s, h.trans t.isLt⟩ else 0

/-- **The operator of step `t` of a program** for the word of records `l`: the Kraus operator of
the instruction for the record `l t` if its guard holds on the records before `t`, and that of
`skip` otherwise. -/
noncomputable def progOp (P : List (GInstr κ)) (t : Fin P.length) (l : Fin P.length → F2) :
    Matrix (κ → F2) (κ → F2) ℂ :=
  if (P.get t).guard (pastRec t l) then (P.get t).instr.kraus (l t)
  else (LInstr.skip : LInstr κ).kraus (l t)

/-- **The law of the output of a program** from the state `φ`: the weight of the output `x` is
the total squared norm of the branches whose records give `x`. -/
noncomputable def progLaw {X : Type*} [DecidableEq X] (P : List (GInstr κ))
    (out : (Fin P.length → F2) → X) (φ : (κ → F2) → ℂ) (x : X) : ℝ :=
  ∑ l with out l = x, vecNormSq (runProd P.length (progOp P) l *ᵥ φ)

/-- The records before step `t` depend only on the records at the steps before `t`. -/
theorem pastRec_congr {n : ℕ} (t : Fin n) {l l' : Fin n → F2} (h : ∀ s < t, l s = l' s) :
    pastRec t l = pastRec t l' := by
  funext s
  unfold pastRec
  split_ifs with hs
  · exact h _ hs
  · rfl

/-- The operator of step `t` of a program depends only on the records up to step `t`. -/
theorem progOp_congr (P : List (GInstr κ)) (t : Fin P.length) {l l' : Fin P.length → F2}
    (h : ∀ s ≤ t, l s = l' s) : progOp P t l = progOp P t l' := by
  unfold progOp
  rw [pastRec_congr t fun s hs => h s hs.le, h t le_rfl]

/-- **A program is a quantum instrument**: the squared norms of its branches add up to the
squared norm of the state. -/
theorem sum_vecNormSq_progOp (P : List (GInstr κ)) (φ : (κ → F2) → ℂ) :
    ∑ l, vecNormSq (runProd P.length (progOp P) l *ᵥ φ) = vecNormSq φ := by
  have key := sum_vecNormSq_runProd_eq (Θ := F2) P.length (progOp P) (fun _ => ())
    (fun t ω ω' h => progOp_congr P t h) (fun t ω _ ψ => by
      have hp' : ∀ θ, pastRec t (Function.update ω t θ) = pastRec t ω := fun θ =>
        pastRec_congr t fun s hs => Function.update_of_ne hs.ne _ _
      simp only [progOp, hp', Function.update_self]
      split_ifs
      · exact LInstr.sum_vecNormSq_kraus _ ψ
      · exact LInstr.sum_vecNormSq_kraus _ ψ) (fun _ => ()) φ
  simpa using key

-- SKEL unit=g17.su3_logic size=L route=induction on the word with a Pauli frame read from records
/-- **Compilation of Clifford + `T` words into lattice-surgery programs.** For every word `gl`
over `{H, T, T†, CNOT}` on the qubits `ι` there are a program on the logical qubits `ι` and one
ancilla, of at most `6 |gl| + 2 |ι|` instructions, and an output function of its records, such
that from every normalized state the law of the output is the Born distribution of the circuit
applied to `|0…0⟩`. -/
theorem exists_program {ι : Type} [Fintype ι] [DecidableEq ι]
    (gl : List (MagicRealize.RGate ι)) :
    ∃ (P : List (GInstr (Option ι))) (out : (Fin P.length → F2) → ι → F2),
      P.length ≤ 6 * gl.length + 2 * Fintype.card ι ∧
      ∀ φ : (Option ι → F2) → ℂ, vecNormSq φ = 1 → ∀ x : ι → F2,
        progLaw P out φ x = CompilingBudget.born (CompilingBudget.circuitOut
          (gl.reverse.map MagicRealize.RGate.mat).prod (EuclideanSpace.single 0 1)) x := by
  sorry

end SurfaceComputation
