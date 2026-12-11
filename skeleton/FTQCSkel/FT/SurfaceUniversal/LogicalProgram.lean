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

namespace LogicalCompile

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The sign `(-1)^a` of a bit. -/
def sgn (a : F2) : ℂ := if a = 0 then 1 else -1

/-- The sign of a sum of bits is the product of the signs. -/
theorem sgn_add (a b : F2) : sgn (a + b) = sgn a * sgn b := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [sgn, show (1 : F2) + 1 = 0 from rfl]

/-- The sign of zero. -/
@[simp] theorem sgn_zero : sgn 0 = 1 := by simp [sgn]

/-- The sign of a bit as a power of `-1`. -/
theorem neg_one_pow_val (a : F2) : (-1 : ℂ) ^ a.val = sgn a := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> simp [sgn, show (1 : F2).val = 1 from rfl]

/-- A sign has squared modulus one. -/
@[simp] theorem normSq_sgn (a : F2) : Complex.normSq (sgn a) = 1 := by
  unfold sgn; split_ifs <;> simp

/-- The character `v ↦ (-1)^{z · v}` of `F₂^ι`. -/
def ch (z v : ι → F2) : ℂ := sgn (∑ k, z k * v k)

omit [DecidableEq ι] in
/-- The character is multiplicative in its argument. -/
theorem ch_add_right (z v w : ι → F2) : ch z (v + w) = ch z v * ch z w := by
  simp only [ch, Pi.add_apply, mul_add, Finset.sum_add_distrib, sgn_add]

omit [DecidableEq ι] in
/-- The character is multiplicative in its label. -/
theorem ch_add_left (z z' v : ι → F2) : ch (z + z') v = ch z v * ch z' v := by
  simp only [ch, Pi.add_apply, add_mul, Finset.sum_add_distrib, sgn_add]

/-- The character on a vector with one nonzero coordinate. -/
theorem ch_single_right (z : ι → F2) (q : ι) (a : F2) : ch z (Pi.single q a) = sgn (z q * a) := by
  simp [ch, Pi.single_apply]

/-- The character with a label with one nonzero coordinate. -/
theorem ch_single_left (q : ι) (a : F2) (v : ι → F2) : ch (Pi.single q a) v = sgn (a * v q) := by
  simp [ch, Pi.single_apply]

omit [DecidableEq ι] in
/-- The character of the zero label. -/
@[simp] theorem ch_zero_left (v : ι → F2) : ch 0 v = 1 := by simp [ch]

omit [DecidableEq ι] in
/-- The character has squared modulus one. -/
@[simp] theorem normSq_ch (z v : ι → F2) : Complex.normSq (ch z v) = 1 := normSq_sgn _

/-- The Pauli operator `X^x Z^z` applied to a vector. -/
def pf (x z : ι → F2) (ψ : (ι → F2) → ℂ) : (ι → F2) → ℂ := fun v => ch z (v + x) * ψ (v + x)

omit [DecidableEq ι] in
/-- The trivial Pauli operator. -/
@[simp] theorem pf_zero (ψ : (ι → F2) → ℂ) : pf 0 0 ψ = ψ := by
  funext v; simp [pf]

omit [DecidableEq ι] in
/-- A Pauli operator is linear. -/
theorem pf_smul (x z : ι → F2) (c : ℂ) (ψ : (ι → F2) → ℂ) : pf x z (c • ψ) = c • pf x z ψ := by
  funext v; simp only [pf, Pi.smul_apply, smul_eq_mul]; ring

/-- A Pauli operator preserves the squared norm. -/
theorem vecNormSq_pf (x z : ι → F2) (ψ : (ι → F2) → ℂ) : vecNormSq (pf x z ψ) = vecNormSq ψ := by
  simp only [vecNormSq, pf, Complex.normSq_mul, normSq_ch, one_mul]
  exact Fintype.sum_equiv (Equiv.addRight x) _ _ fun _ => rfl

/-- The vector `ψ ⊗ χ` of the data qubits `ι` and the ancilla. -/
def tens (ψ : (ι → F2) → ℂ) (χ : F2 → ℂ) : (Option ι → F2) → ℂ :=
  fun u => ψ (fun i => u (some i)) * χ (u none)

omit [Fintype ι] [DecidableEq ι] in
/-- A scalar moves from the data factor to the ancilla factor. -/
theorem tens_smul_left (c : ℂ) (ψ : (ι → F2) → ℂ) (χ : F2 → ℂ) :
    tens (c • ψ) χ = tens ψ (c • χ) := by
  funext u; simp only [tens, Pi.smul_apply, smul_eq_mul]; ring

omit [Fintype ι] [DecidableEq ι] in
/-- A scalar on the whole vector moves to the ancilla factor. -/
theorem smul_tens (c : ℂ) (ψ : (ι → F2) → ℂ) (χ : F2 → ℂ) :
    c • tens ψ χ = tens ψ (c • χ) := by
  funext u; simp only [tens, Pi.smul_apply, smul_eq_mul]; ring

/-- The squared norm of `ψ ⊗ χ`. -/
theorem vecNormSq_tens (ψ : (ι → F2) → ℂ) (χ : F2 → ℂ) :
    vecNormSq (tens ψ χ) = vecNormSq ψ * vecNormSq χ := by
  simp only [vecNormSq, tens, Complex.normSq_mul]
  rw [← Fintype.sum_equiv (Equiv.piOptionEquivProd (β := fun _ => F2)).symm
    (fun p => Complex.normSq (ψ p.2) * Complex.normSq (χ p.1)) _ fun p => rfl,
    Fintype.sum_prod_type, Finset.sum_mul_sum, Finset.sum_comm]

/-- The diagonal operator `d` on the qubit `q`. -/
def dg (q : ι) (d : F2 → ℂ) (ψ : (ι → F2) → ℂ) : (ι → F2) → ℂ := fun v => d (v q) * ψ v

omit [DecidableEq ι] in
/-- A diagonal operator passes through a Pauli operator. -/
theorem dg_pf (q : ι) (d : F2 → ℂ) (x z : ι → F2) (W : (ι → F2) → ℂ) :
    dg q d (pf x z W) = pf x z (dg q (fun y => d (y + x q)) W) := by
  funext v
  simp only [dg, pf, Pi.add_apply, add_assoc, F2.add_self, add_zero]
  ring

/-- The diagonal sign `Z^a` on the qubit `q` is absorbed into the Pauli frame. -/
theorem pf_dg_sgn (q : ι) (a : F2) (d : F2 → ℂ) (x z : ι → F2) (W : (ι → F2) → ℂ) :
    pf x z (dg q (fun y => sgn (a * y) * d y) W) = pf x (z + Pi.single q a) (dg q d W) := by
  funext v
  simp only [pf, dg, ch_add_left, ch_single_left]
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- Two diagonal operators on the same qubit compose. -/
theorem dg_dg (q : ι) (d d' : F2 → ℂ) (W : (ι → F2) → ℂ) :
    dg q d (dg q d' W) = dg q (fun y => d y * d' y) W := by
  funext v; simp only [dg]; ring

omit [Fintype ι] [DecidableEq ι] in
/-- A scalar factor of a diagonal operator. -/
theorem dg_const_mul (q : ι) (c : ℂ) (d : F2 → ℂ) (W : (ι → F2) → ℂ) :
    dg q (fun y => c * d y) W = c • dg q d W := by
  funext v; simp only [dg, Pi.smul_apply, smul_eq_mul]; ring

/-- The rotation `R_θ` on a qubit as a diagonal operator. -/
theorem rot_mulVec (θ : ℝ) (q : ι) (W : (ι → F2) → ℂ) :
    Clifford.rot θ q *ᵥ W = dg q (MagicRealize.rf θ) W := by
  funext v
  rw [Clifford.rot, MagicRealize.rot_eq_diagonal, MagicRealize.onSite_diagonal_mulVec]
  rfl

omit [Fintype ι] in
/-- A coordinate update as the addition of a vector with one nonzero coordinate. -/
theorem update_eq_add_single (w : ι → F2) (q : ι) (c : F2) :
    Function.update w q c = w + Pi.single q (c + w q) := by
  funext i
  by_cases hi : i = q
  · subst hi
    have h : ∀ a b : F2, a = b + (a + b) := by decide
    simpa using h c (w i)
  · simp [hi]

/-- The character at an updated vector. -/
theorem ch_update (z w : ι → F2) (q : ι) (c : F2) :
    ch z (Function.update w q c) = ch z w * sgn (z q * (c + w q)) := by
  rw [update_eq_add_single, ch_add_right, ch_single_right]

/-- The action of an operator on one qubit. -/
theorem onSite_mulVec {Q : Type} [Fintype Q] [DecidableEq Q] (q : Q) (K : Matrix F2 F2 ℂ)
    (ψ : (Q → F2) → ℂ) (v : Q → F2) :
    (Qubit.onSite q K *ᵥ ψ) v = ∑ c, K (v q) c * ψ (Function.update v q c) := by
  have hc : ∀ c, K (v q) c * ψ (Function.update v q c) =
      ∑ s, if s = Function.update v q c then K (v q) (s q) * ψ s else 0 := fun c => by
    rw [Finset.sum_ite_eq']; simp
  simp only [mulVec, dotProduct, CompilingEmbedded.onSite_apply_entry', hc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : ∀ i ≠ q, v i = s i
  · have hs : s = Function.update v q (s q) := funext fun i => by
      by_cases hi : i = q
      · subst hi; simp
      · simp [hi, h i hi]
    rw [Finset.sum_eq_single (s q)]
    · simp only [← hs, ↓reduceIte, eq_true h]
    · intro c _ hc
      have : s ≠ Function.update v q c := fun hs' => hc (by rw [hs']; simp)
      simp only [this, ↓reduceIte]
    · simp
  · simp only [eq_false h, ↓reduceIte, zero_mul]
    refine (Finset.sum_eq_zero fun c _ => ?_).symm
    have : s ≠ Function.update v q c := fun hs => h fun i hi => by rw [hs]; simp [hi]
    simp only [this, ↓reduceIte]

/-- The action of the Hadamard gate on one qubit. -/
theorem hadamard_mulVec (q : ι) (ψ : (ι → F2) → ℂ) (v : ι → F2) :
    (Clifford.hadamard q *ᵥ ψ) v =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ∑ c, sgn (v q * c) * ψ (Function.update v q c) := by
  rw [Clifford.hadamard, onSite_mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h : ∀ a b : F2, (-1 : ℂ) ^ (a.val * b.val) = sgn (a * b) := by
    intro a b
    rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
      simp [sgn, show (1 : F2).val = 1 from rfl]
  simp only [Qubit.hadamard, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, h]
  ring

/-- The reset of the ancilla in a product vector. -/
theorem resetOp_none_tens (s : F2 → ℂ) (c : F2) (ψ : (ι → F2) → ℂ) (χ : F2 → ℂ) :
    resetOp none s c *ᵥ tens ψ χ = tens ψ (χ c • s) := by
  funext u
  simp only [resetOp_mulVec, tens, Pi.smul_apply, smul_eq_mul, Function.update_self,
    Function.update_of_ne (Option.some_ne_none _)]
  ring

/-- **Teleportation through the ancilla**: the measurement of `Z_q Z_a` with outcome `b`, then
of `X_a` with outcome `a`, acts on the data as the diagonal operator
`y ↦ μ(y + b) (-1)^{a (y + b)}` on `q` and leaves the ancilla in `(-1)^{a w} / 2`. -/
theorem teleport_tens (q : ι) (μ : F2 → ℂ) (b a : F2) (ψ : (ι → F2) → ℂ) :
    xProj (Pi.single none 1) a *ᵥ (zProj (Pi.single (some q) 1 + Pi.single none 1) b *ᵥ
      tens ψ μ) = tens (dg q (fun y => μ (y + b) * sgn (a * (y + b))) ψ)
        (fun w => 2⁻¹ * sgn (a * w)) := by
  funext u
  have h1 : (fun i => (u + Pi.single none (1 : F2) : Option ι → F2) (some i)) =
      fun i => u (some i) := by
    funext i; simp
  have h2 : ∀ u' : Option ι → F2,
      ∑ k, (Pi.single (some q) 1 + Pi.single none 1 : Option ι → F2) k * u' k =
        u' (some q) + u' none := fun u' => by
    simp [add_mul, Finset.sum_add_distrib, Pi.single_apply]
  simp only [xProj_mulVec, zProj_mulVec, h2, tens, dg, neg_one_pow_val, h1]
  simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Option.some_ne_none _),
    add_zero]
  generalize u (some q) = y
  generalize u none = w
  rcases F2.eq_zero_or_eq_one y with rfl | rfl <;> rcases F2.eq_zero_or_eq_one w with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [sgn, show (1 : F2) + 1 = 0 from rfl] <;> ring

omit [Fintype ι] in
/-- The data part of an updated configuration of the data qubits and the ancilla. -/
theorem update_some_data (u : Option ι → F2) (q : ι) (c : F2) :
    (fun i => Function.update u (some q) c (some i)) =
      Function.update (fun i => u (some i)) q c := by
  funext i
  by_cases hi : i = q
  · subst hi; simp
  · simp [hi]

/-- The Hadamard gate on a data qubit of a product vector. -/
theorem hadamard_some_tens (q : ι) (ψ : (ι → F2) → ℂ) (χ : F2 → ℂ) :
    Clifford.hadamard (some q) *ᵥ tens ψ χ = tens (Clifford.hadamard q *ᵥ ψ) χ := by
  funext u
  simp only [hadamard_mulVec, tens, update_some_data,
    Function.update_of_ne (Option.some_ne_none q).symm, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

/-- The sign identity behind `hadamard_pf`. -/
theorem sgn_hadamard (v x z c : F2) :
    sgn (v * (c + x)) * sgn (z * (c + (v + x))) =
      sgn (x * z) * sgn ((x + z) * v) * sgn ((x + z) * x) * sgn ((z + (x + z)) * (x + z)) *
        sgn ((v + (x + (x + z))) * c) := by
  simp only [← sgn_add]
  congr 1
  revert v x z c
  decide

/-- **The Hadamard gate through the Pauli frame**: `H X^x Z^z = ± X^{x'} Z^{z'} H`, the bits of
the qubit `q` exchanged. -/
theorem hadamard_pf (q : ι) (x z : ι → F2) (W : (ι → F2) → ℂ) :
    Clifford.hadamard q *ᵥ pf x z W = sgn (x q * z q) •
      pf (x + Pi.single q (x q + z q)) (z + Pi.single q (x q + z q))
        (Clifford.hadamard q *ᵥ W) := by
  funext v
  have e1 : ∀ c, Function.update v q (c + x q) + x = Function.update (v + x) q c := fun c => by
    funext i
    by_cases hi : i = q
    · subst hi; simp [add_assoc, F2.add_self]
    · simp [hi]
  have e2 : ∀ c, Function.update (v + x + Pi.single q (x q + z q)) q c =
      Function.update (v + x) q c := fun c => by
    funext i
    by_cases hi : i = q
    · subst hi; simp
    · simp [hi]
  have e3 : v + (x + Pi.single q (x q + z q)) = (v + x) + Pi.single q (x q + z q) := by
    rw [add_assoc]
  simp only [Pi.smul_apply, smul_eq_mul, pf, hadamard_mulVec]
  rw [← Equiv.sum_comp (Equiv.addRight (x q))]
  simp only [Equiv.coe_addRight, e1, ch_update, e3, e2, ch_add_left, ch_add_right,
    ch_single_left, ch_single_right, Pi.add_apply, Pi.single_eq_same, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  linear_combination ((Real.sqrt 2 : ℂ)⁻¹ * ch z v * ch z x * W (Function.update (v + x) q c)) *
    sgn_hadamard (v q) (x q) (z q) c

/-- **The `CNOT` gadget on the ancilla**: from the ancilla in a constant state, the measurements
of `Z_c Z_a`, `X_a X_u` and `Z_a` with outcomes `m₁`, `m₂`, `m₃` act on the data as
`X_u^{m₁ + m₃}` and `Z_c^{m₂}` after the `CNOT`. -/
theorem cnot_tens (c u : ι) (hcu : c ≠ u) (k : ℂ) (m1 m2 m3 : F2) (ψ : (ι → F2) → ℂ) :
    zProj (Pi.single none 1) m3 *ᵥ (xProj (Pi.single none 1 + Pi.single (some u) 1) m2 *ᵥ
      (zProj (Pi.single (some c) 1 + Pi.single none 1) m1 *ᵥ tens ψ (fun _ => k))) =
    tens (fun v => sgn (m2 * (v c + (m1 + m3))) * ψ (v + Pi.single u (v c + (m1 + m3))))
      (fun w => 2⁻¹ * k * if w = m3 then 1 else 0) := by
  funext u'
  have hs1 : ∀ u'' : Option ι → F2, ∑ k, (Pi.single none 1 : Option ι → F2) k * u'' k =
      u'' none := fun u'' => by simp [Pi.single_apply]
  have hs2 : ∀ u'' : Option ι → F2,
      ∑ k, (Pi.single (some c) 1 + Pi.single none 1 : Option ι → F2) k * u'' k =
        u'' (some c) + u'' none := fun u'' => by
    simp [add_mul, Finset.sum_add_distrib, Pi.single_apply]
  have hd : (fun i => (u' + (Pi.single none 1 + Pi.single (some u) 1) : Option ι → F2) (some i))
      = (fun i => u' (some i)) + Pi.single u 1 := by
    funext i
    by_cases hi : i = u
    · subst hi; simp
    · simp [hi]
  have hc : (u' + (Pi.single none 1 + Pi.single (some u) 1) : Option ι → F2) (some c) =
      u' (some c) := by simp [hcu]
  have hn : (u' + (Pi.single none 1 + Pi.single (some u) 1) : Option ι → F2) none =
      u' none + 1 := by simp
  simp only [zProj_mulVec, xProj_mulVec, hs1, hs2, tens, hd, hc, hn, neg_one_pow_val]
  generalize u' (some c) = y
  generalize u' none = w
  generalize (fun i => u' (some i)) = v
  rcases F2.eq_zero_or_eq_one y with rfl | rfl <;> rcases F2.eq_zero_or_eq_one w with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one m1 with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one m2 with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one m3 with rfl | rfl <;>
    simp [sgn, show (1 : F2) + 1 = 0 from rfl] <;> ring

/-- The sign identity behind `cnot_pf`. -/
theorem sgn_cnot (vc xc s zu m2 : F2) :
    sgn (m2 * (vc + s)) * sgn (zu * (vc + s)) =
      sgn (m2 * (s + xc)) * sgn ((zu + m2) * vc) * sgn ((zu + m2) * xc) * sgn (zu * (xc + s)) := by
  simp only [← sgn_add]
  congr 1
  revert vc xc s zu m2
  decide

/-- **The `CNOT` through the Pauli frame**: the data map of the `CNOT` gadget applied to
`X^x Z^z W` is `± X^{x'} Z^{z'}` applied to `CNOT W`. -/
theorem cnot_pf (c u : ι) (hcu : c ≠ u) (s m2 : F2) (x z : ι → F2) (W : (ι → F2) → ℂ) :
    (fun v => sgn (m2 * (v c + s)) * pf x z W (v + Pi.single u (v c + s))) =
      sgn (m2 * (s + x c)) • pf (x + Pi.single u (x c + s)) (z + Pi.single c (z u + m2))
        (Clifford.cnot c u *ᵥ W) := by
  funext v
  have e1 : v + Pi.single u (v c + s) + x = (v + x) + Pi.single u (v c + s) := add_right_comm _ _ _
  have e2 : Function.update (v + (x + Pi.single u (x c + s))) u
      ((v + (x + Pi.single u (x c + s)) : ι → F2) u + (v + (x + Pi.single u (x c + s)) : ι → F2) c)
        = (v + x) + Pi.single u (v c + s) := by
    funext i
    by_cases hi : i = u
    · subst hi
      have h : ∀ a b d e f : F2, a + (b + (d + f)) + (e + d) = a + b + (e + f) := by decide
      simp [Ne.symm hcu, h]
    · simp [hi]
  simp only [Pi.smul_apply, smul_eq_mul, pf, MagicRealize.cnot_mulVec hcu]
  rw [e1, e2]
  simp only [ch_add_left, ch_single_left, ch_add_right, ch_single_right, Pi.add_apply,
    Pi.single_eq_of_ne hcu.symm, add_zero]
  linear_combination (ch z v * ch z x * W (v + x + Pi.single u (v c + s))) *
    sgn_cnot (v c) (x c) s (z u) m2

/-- A diagonal operator on `q` that differs from `d'` by the sign `Z^e` and the factor `κ` is
absorbed into the Pauli frame. -/
theorem pf_dg_eq (x z : ι → F2) (q : ι) {d d' : F2 → ℂ} (e : F2) (κ : ℂ)
    (h : ∀ y, d y = κ * (sgn (e * y) * d' y)) (W : (ι → F2) → ℂ) :
    pf x z (dg q d W) = κ • pf x (z + Pi.single q e) (dg q d' W) := by
  funext v
  simp only [pf, dg, h, Pi.smul_apply, smul_eq_mul, ch_add_left, ch_single_left, Pi.add_apply]
  ring

/-- **Teleportation of a rotation into the frame**: the reset of the ancilla to `R_θ |+⟩`
with outcome `c`, then the measurements of `Z_q Z_a` and of `X_a` with outcomes `b` and `a`,
act on `X^x Z^z W` as `X^x Z^{z + a e_q}` applied to the diagonal operator
`y ↦ R_θ(y + x_q + b)` on `W`, up to a scalar that goes to the ancilla. -/
theorem tPart (q : ι) (θ : ℝ) (c b a : F2) (x z : ι → F2) (W : (ι → F2) → ℂ) (χ : F2 → ℂ) :
    xProj (Pi.single none 1) a *ᵥ (zProj (Pi.single (some q) 1 + Pi.single none 1) b *ᵥ
      (resetOp none (Qubit.rot θ *ᵥ GateTeleportation.ketPlus) c *ᵥ tens (pf x z W) χ)) =
    tens (pf x (z + Pi.single q a) (dg q (fun y => MagicRealize.rf θ (y + (x q + b))) W))
      ((χ c * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * sgn (a * (x q + b))) • fun w => 2⁻¹ * sgn (a * w)) := by
  rw [resetOp_none_tens, teleport_tens]
  funext u
  simp only [tens, dg, pf, Pi.smul_apply, smul_eq_mul, ch_add_left, ch_single_left, Pi.add_apply,
    MagicRealize.rot_eq_diagonal, mulVec_diagonal, GateTeleportation.ketPlus]
  generalize u (some q) = y
  generalize u none = w
  generalize (fun i => u (some i)) = v
  generalize x q = xq
  rcases F2.eq_zero_or_eq_one y with rfl | rfl <;> rcases F2.eq_zero_or_eq_one xq with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one w with rfl | rfl <;>
    simp [sgn, show (1 : F2) + 1 = 0 from rfl] <;> ring

/-- The diagonal entries of `R_θ` as exponentials. -/
theorem rf_eq (θ : ℝ) (y : F2) :
    MagicRealize.rf θ y = Complex.exp (((if y = 0 then -θ else θ : ℝ)) * Complex.I) := by
  rcases F2.eq_zero_or_eq_one y with rfl | rfl
  · simp [MagicRealize.rf_zero]
  · simp [MagicRealize.rf_one]

/-- The negative of a phase. -/
theorem neg_exp (t : ℝ) : -Complex.exp ((t : ℂ) * Complex.I) =
    Complex.exp (((t - Real.pi : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]

/-- The phase-gate correction after the teleported `T†`: `R_{±π/4} R_{-π/8} = R_{π/8}` up to `Z`
and a phase. -/
theorem rf_t_corr (y d : F2) :
    MagicRealize.rf (Real.pi / 4) (y + d) * MagicRealize.rf (Real.pi / 8) (y + 1) =
      (if d = 0 then 1 else Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I)) *
        (sgn (d * y) * MagicRealize.rf (Real.pi / 8) y) := by
  rcases F2.eq_zero_or_eq_one y with rfl | rfl <;> rcases F2.eq_zero_or_eq_one d with rfl | rfl <;>
    simp only [rf_eq, sgn, show (1 : F2) + 1 = 0 from rfl, add_zero, zero_add, mul_zero, mul_one,
      one_mul, ↓reduceIte, one_ne_zero, neg_mul, neg_exp, MagicRealize.exp_mul_exp] <;>
    congr 2 <;> push_cast <;> ring

/-- The negative of a phase, with the opposite turn. -/
theorem neg_exp' (t : ℝ) : -Complex.exp ((t : ℂ) * Complex.I) =
    Complex.exp (((t + Real.pi : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]

/-- The phase-gate correction after the teleported `T`: `R_{±π/4} R_{π/8} = R_{-π/8}` up to `Z`
and a phase. -/
theorem rf_tdg_corr (y d : F2) :
    MagicRealize.rf (Real.pi / 4) (y + d) * MagicRealize.rf (Real.pi / 8) y =
      (if d = 1 then 1 else Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I)) *
        (sgn ((d + 1) * y) * MagicRealize.rf (-(Real.pi / 8)) y) := by
  rcases F2.eq_zero_or_eq_one y with rfl | rfl <;> rcases F2.eq_zero_or_eq_one d with rfl | rfl <;>
    simp only [rf_eq, sgn, show (1 : F2) + 1 = 0 from rfl, add_zero, zero_add, mul_zero, mul_one,
      one_mul, ↓reduceIte, one_ne_zero, zero_ne_one, neg_mul, neg_exp',
      MagicRealize.exp_mul_exp] <;>
    congr 2 <;> push_cast <;> ring

/-- `R_θ (y + 1) = R_{-θ} y`. -/
theorem rf_add_one (θ : ℝ) (y : F2) : MagicRealize.rf θ (y + 1) = MagicRealize.rf (-θ) y := by
  rcases F2.eq_zero_or_eq_one y with rfl | rfl <;>
    simp [rf_eq, show (1 : F2) + 1 = 0 from rfl]

section Gadgets

/-- The operator of the guarded instruction `G` on the records `r`, with the recorded bit `b`. -/
noncomputable def gk (G : GInstr κ) (r : ℕ → F2) (b : F2) : Matrix (κ → F2) (κ → F2) ℂ :=
  if G.guard r then G.instr.kraus b else (LInstr.skip : LInstr κ).kraus b

/-- The instruction `I` without guard. -/
def ug (I : LInstr κ) : GInstr κ := ⟨fun _ => true, I⟩

/-- The operator of an instruction without guard. -/
@[simp] theorem gk_ug (I : LInstr κ) (r : ℕ → F2) (b : F2) : gk (ug I) r b = I.kraus b := by
  simp [gk, ug]

/-- The action of `skip`: the identity for the record `0`, zero for the record `1`. -/
theorem skip_kraus_mulVec (b : F2) (ψ : (κ → F2) → ℂ) :
    (LInstr.skip : LInstr κ).kraus b *ᵥ ψ = (if b = 0 then 1 else 0 : ℂ) • ψ := by
  by_cases h : b = 0 <;> simp [LInstr.kraus, h]

/-- The action of the Hadamard instruction. -/
theorem had_kraus_mulVec (i : κ) (b : F2) (ψ : (κ → F2) → ℂ) :
    (LInstr.had i).kraus b *ᵥ ψ = (if b = 0 then 1 else 0 : ℂ) • (Clifford.hadamard i *ᵥ ψ) := by
  by_cases h : b = 0 <;> simp [LInstr.kraus, h]

end Gadgets

open MagicRealize in
/-- The frame `(x, z)` after the gadget of the gate `g` whose six steps start at the position
`o`, from the frame `F` and the records `r`. -/
def step (g : RGate ι) (o : ℕ) (r : ℕ → F2) (F : (ι → F2) × (ι → F2)) :
    (ι → F2) × (ι → F2) :=
  match g with
  | .had q => (F.1 + Pi.single q (F.1 q + F.2 q), F.2 + Pi.single q (F.1 q + F.2 q))
  | .t q => (F.1, if F.1 q + r (o + 1) = 1 then
      F.2 + Pi.single q (r (o + 2)) + Pi.single q (r (o + 5)) + Pi.single q (F.1 q + r (o + 4))
      else F.2 + Pi.single q (r (o + 2)))
  | .tdg q => (F.1, if F.1 q + r (o + 1) = 0 then
      F.2 + Pi.single q (r (o + 2)) + Pi.single q (r (o + 5)) +
        Pi.single q (F.1 q + r (o + 4) + 1)
      else F.2 + Pi.single q (r (o + 2)))
  | .cx c u _ => (F.1 + Pi.single u (F.1 c + (r (o + 1) + r (o + 3))),
      F.2 + Pi.single c (F.2 u + r (o + 2)))

open MagicRealize in
/-- **The gadget of a gate**: the six guarded instructions realizing `g` when they start at the
position `o` and the frame before them is `F` of the records. -/
def gadget (o : ℕ) (F : (ℕ → F2) → (ι → F2) × (ι → F2)) : RGate ι → ℕ → GInstr (Option ι)
  | .had q, 0 => ug (.had (some q))
  | .t _, 0 => ug (.prep none .magicT)
  | .t q, 1 => ug (.mzz (some q) none)
  | .t _, 2 => ug (.mx none)
  | .t q, 3 => ⟨fun r => decide ((F r).1 q + r (o + 1) = 1), .prep none .stateY⟩
  | .t q, 4 => ⟨fun r => decide ((F r).1 q + r (o + 1) = 1), .mzz (some q) none⟩
  | .t q, 5 => ⟨fun r => decide ((F r).1 q + r (o + 1) = 1), .mx none⟩
  | .tdg _, 0 => ug (.prep none .magicT)
  | .tdg q, 1 => ug (.mzz (some q) none)
  | .tdg _, 2 => ug (.mx none)
  | .tdg q, 3 => ⟨fun r => decide ((F r).1 q + r (o + 1) = 0), .prep none .stateY⟩
  | .tdg q, 4 => ⟨fun r => decide ((F r).1 q + r (o + 1) = 0), .mzz (some q) none⟩
  | .tdg q, 5 => ⟨fun r => decide ((F r).1 q + r (o + 1) = 0), .mx none⟩
  | .cx _ _ _, 0 => ug (.prep none .plus)
  | .cx c _ _, 1 => ug (.mzz (some c) none)
  | .cx _ u _, 2 => ug (.mxx none (some u))
  | .cx _ _ _, 3 => ug (.mz none)
  | _, _ => ug .skip

/-- The six operators of a gadget applied to a vector, on the records `r`. -/
noncomputable def runGadget (o : ℕ) (F : (ℕ → F2) → (ι → F2) × (ι → F2))
    (g : MagicRealize.RGate ι) (r : ℕ → F2) (ψ : (Option ι → F2) → ℂ) : (Option ι → F2) → ℂ :=
  gk (gadget o F g 5) r (r (o + 5)) *ᵥ (gk (gadget o F g 4) r (r (o + 4)) *ᵥ
    (gk (gadget o F g 3) r (r (o + 3)) *ᵥ (gk (gadget o F g 2) r (r (o + 2)) *ᵥ
      (gk (gadget o F g 1) r (r (o + 1)) *ᵥ (gk (gadget o F g 0) r (r (o + 0)) *ᵥ ψ)))))

/-- **The gadget of a gate realizes the gate in the Pauli frame**: on `X^x Z^z W ⊗ χ`, where
`(x, z)` is the frame before the gadget, the gadget produces `X^{x'} Z^{z'} g W ⊗ χ'` with the
frame `(x', z')` given by `step`. -/
theorem runGadget_eq (o : ℕ) (F : (ℕ → F2) → (ι → F2) × (ι → F2)) (g : MagicRealize.RGate ι)
    (r : ℕ → F2) (W : (ι → F2) → ℂ) (χ : F2 → ℂ) :
    ∃ χ', runGadget o F g r (tens (pf (F r).1 (F r).2 W) χ) =
      tens (pf (step g o r (F r)).1 (step g o r (F r)).2 (g.mat *ᵥ W)) χ' := by
  cases g with
  | had q =>
    simp only [runGadget, gadget, gk_ug, skip_kraus_mulVec, had_kraus_mulVec,
      hadamard_some_tens, hadamard_pf, smul_tens, tens_smul_left, step, MagicRealize.RGate.mat]
    exact ⟨_, rfl⟩
  | t q =>
    have h3 := tPart q (Real.pi / 8) (r (o + 0)) (r (o + 1)) (r (o + 2)) (F r).1 (F r).2 W χ
    simp only [runGadget, gadget, gk_ug, LInstr.kraus, PrepState.vec,
      GateTeleportation.magicStateT, h3]
    by_cases hδ : (F r).1 q + r (o + 1) = 1
    · have hd : ∀ y, MagicRealize.rf (Real.pi / 4) (y + ((F r).1 q + r (o + 4))) *
          MagicRealize.rf (Real.pi / 8) (y + 1) =
          (if (F r).1 q + r (o + 4) = 0 then 1 else
            Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I)) *
          (sgn (((F r).1 q + r (o + 4)) * y) * MagicRealize.rf (Real.pi / 8) y) := fun y =>
        rf_t_corr y _
      simp only [gk, hδ, decide_true, ↓reduceIte, LInstr.kraus, PrepState.vec, ketY]
      rw [tPart, dg_dg, pf_dg_eq _ _ q _ _ hd]
      simp only [step, hδ, ↓reduceIte, MagicRealize.RGate.mat, rot_mulVec, tens_smul_left]
      exact ⟨_, rfl⟩
    · have hδ0 : (F r).1 q + r (o + 1) = 0 := (F2.eq_zero_or_eq_one _).resolve_right hδ
      have hd : ∀ y, MagicRealize.rf (Real.pi / 8) (y + ((F r).1 q + r (o + 1))) =
          1 * (sgn (0 * y) * MagicRealize.rf (Real.pi / 8) y) := fun y => by
        rw [hδ0]; simp
      simp only [gk, hδ, decide_false, Bool.false_eq_true, ↓reduceIte, skip_kraus_mulVec,
        smul_tens]
      rw [pf_dg_eq _ _ q _ _ hd]
      simp only [step, hδ, ↓reduceIte, MagicRealize.RGate.mat, rot_mulVec, tens_smul_left,
        Pi.single_zero, add_zero]
      exact ⟨_, rfl⟩
  | tdg q =>
    have h3 := tPart q (Real.pi / 8) (r (o + 0)) (r (o + 1)) (r (o + 2)) (F r).1 (F r).2 W χ
    simp only [runGadget, gadget, gk_ug, LInstr.kraus, PrepState.vec,
      GateTeleportation.magicStateT, h3]
    by_cases hδ : (F r).1 q + r (o + 1) = 0
    · have hd : ∀ y, MagicRealize.rf (Real.pi / 4) (y + ((F r).1 q + r (o + 4))) *
          MagicRealize.rf (Real.pi / 8) y =
          (if (F r).1 q + r (o + 4) = 1 then 1 else
            Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I)) *
          (sgn (((F r).1 q + r (o + 4) + 1) * y) * MagicRealize.rf (-(Real.pi / 8)) y) := fun y =>
        rf_tdg_corr y _
      simp only [gk, hδ, decide_true, ↓reduceIte, LInstr.kraus, PrepState.vec, ketY, add_zero]
      rw [tPart, dg_dg, pf_dg_eq _ _ q _ _ hd]
      simp only [step, hδ, ↓reduceIte, MagicRealize.RGate.mat, rot_mulVec, tens_smul_left]
      exact ⟨_, rfl⟩
    · have hδ1 : (F r).1 q + r (o + 1) = 1 := (F2.eq_zero_or_eq_one _).resolve_left hδ
      have hd : ∀ y, MagicRealize.rf (Real.pi / 8) (y + ((F r).1 q + r (o + 1))) =
          1 * (sgn (0 * y) * MagicRealize.rf (-(Real.pi / 8)) y) := fun y => by
        rw [hδ1, rf_add_one]; simp
      simp only [gk, hδ, decide_false, Bool.false_eq_true, ↓reduceIte, skip_kraus_mulVec,
        smul_tens]
      rw [pf_dg_eq _ _ q _ _ hd]
      simp only [step, hδ, ↓reduceIte, MagicRealize.RGate.mat, rot_mulVec, tens_smul_left,
        Pi.single_zero, add_zero]
      exact ⟨_, rfl⟩
  | cx c u h =>
    simp only [runGadget, gadget, gk_ug, skip_kraus_mulVec]
    simp only [LInstr.kraus, PrepState.vec, resetOp_none_tens]
    rw [show χ (r (o + 0)) • GateTeleportation.ketPlus =
      fun _ => χ (r (o + 0)) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ from rfl, cnot_tens _ _ h, cnot_pf _ _ h]
    simp only [smul_tens, tens_smul_left, step, MagicRealize.RGate.mat]
    exact ⟨_, rfl⟩

/-- The position of the qubit `i` in the enumeration of `ι`. -/
noncomputable def idx (i : ι) : ℕ := (Fintype.equivFin ι i : ℕ)

omit [DecidableEq ι] in
/-- The position of a qubit is less than the number of qubits. -/
theorem idx_lt (i : ι) : idx i < Fintype.card ι := (Fintype.equivFin ι i).isLt

/-- **The Pauli frame after the first `k` gadgets** of the word `gl`, whose gadgets start at the
position `N`, as a function of the records. -/
def frame (gl : List (MagicRealize.RGate ι)) (N : ℕ) : ℕ → (ℕ → F2) → (ι → F2) × (ι → F2)
  | 0, _ => (0, 0)
  | k + 1, r => match gl[k]? with
    | some g => step g (N + 6 * k) r (frame gl N k r)
    | none => frame gl N k r

/-- **The instruction at the position `t`** of the program of the word `gl`: the resets of the
data qubits to `|0⟩`, then the six instructions of the gadget of each gate, then the `Z`
measurements of the data qubits. -/
noncomputable def instrAt (gl : List (MagicRealize.RGate ι)) (t : ℕ) : GInstr (Option ι) :=
  if h : t < Fintype.card ι then ug (.prep (some ((Fintype.equivFin ι).symm ⟨t, h⟩)) .zero)
  else match gl[(t - Fintype.card ι) / 6]? with
    | some g => gadget (Fintype.card ι + 6 * ((t - Fintype.card ι) / 6))
        (frame gl (Fintype.card ι) ((t - Fintype.card ι) / 6)) g ((t - Fintype.card ι) % 6)
    | none => if h' : t - (Fintype.card ι + 6 * gl.length) < Fintype.card ι then
        ug (.mz (some ((Fintype.equivFin ι).symm ⟨_, h'⟩))) else ug .skip

/-- The vector after the first `k` operators `B 0, …, B (k - 1)` applied to `φ`. -/
def stv {V : Type*} [Fintype V] (B : ℕ → Matrix V V ℂ) (φ : V → ℂ) : ℕ → V → ℂ
  | 0 => φ
  | k + 1 => B k *ᵥ stv B φ k

/-- A run of operators applied to a vector, step by step. -/
theorem runProd_mulVec_eq {V I : Type*} [Fintype V] [DecidableEq V] (φ : V → ℂ) (ω : I)
    (B : ℕ → Matrix V V ℂ) :
    ∀ (n : ℕ) (A : Fin n → I → Matrix V V ℂ), (∀ t, A t ω = B t) →
      runProd n A ω *ᵥ φ = stv B φ n
  | 0, A, _ => by simp [runProd, stv]
  | n + 1, A, hA => by
    have ih := runProd_mulVec_eq φ ω B n (fun t => A t.castSucc) fun t => hA _
    simp only [runProd] at ih ⊢
    rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.prod_cons, ← mulVec_mulVec, ih, hA]
    rfl

omit [Fintype ι] in
/-- The frame after `k` gadgets depends only on the records before position `N + 6 k`. -/
theorem frame_congr (gl : List (MagicRealize.RGate ι)) (N : ℕ) :
    ∀ (k : ℕ) (r r' : ℕ → F2), (∀ s < N + 6 * k, r s = r' s) → frame gl N k r = frame gl N k r'
  | 0, _, _, _ => rfl
  | k + 1, r, r', h => by
    have ih := frame_congr gl N k r r' fun s hs => h s (by omega)
    simp only [frame]
    cases gl[k]? with
    | none => exact ih
    | some g =>
      have h1 : ∀ j < 6, r (N + 6 * k + j) = r' (N + 6 * k + j) := fun j hj => h _ (by omega)
      rw [ih]
      cases g <;> simp only [step, h1 1 (by norm_num), h1 2 (by norm_num), h1 3 (by norm_num),
        h1 4 (by norm_num), h1 5 (by norm_num)]

omit [Fintype ι] [DecidableEq ι] in
/-- The guard of a gadget instruction depends only on the frame and the second record of the
gadget. -/
theorem gadget_guard_congr (o : ℕ) (F : (ℕ → F2) → (ι → F2) × (ι → F2))
    (g : MagicRealize.RGate ι) (j : ℕ) {r r' : ℕ → F2} (hF : F r = F r')
    (h1 : 1 < j → r (o + 1) = r' (o + 1)) :
    (gadget o F g j).guard r = (gadget o F g j).guard r' := by
  rcases j with _ | _ | _ | _ | _ | _ | j <;> cases g <;>
    simp [gadget, ug, hF, h1]

/-- The guard of the instruction at position `t` depends only on the records before `t`. -/
theorem instrAt_guard_congr (gl : List (MagicRealize.RGate ι)) (t : ℕ) {r r' : ℕ → F2}
    (h : ∀ s < t, r s = r' s) : (instrAt gl t).guard r = (instrAt gl t).guard r' := by
  unfold instrAt
  split_ifs with ht <;> (try split) <;> try rfl
  all_goals
    exact gadget_guard_congr _ _ _ _ (frame_congr gl _ _ r r' fun s hs => h s (by omega))
      fun hj => h _ (by omega)

/-- The operator of step `t` of the program of `gl` on the records `r`. -/
noncomputable def opAt (gl : List (MagicRealize.RGate ι)) (r : ℕ → F2) (t : ℕ) :
    Matrix (Option ι → F2) (Option ι → F2) ℂ :=
  gk (instrAt gl t) r (r t)

/-- The vector after the first `k` steps depends only on the records before `k`. -/
theorem stv_congr (gl : List (MagicRealize.RGate ι)) (φ : (Option ι → F2) → ℂ) :
    ∀ (k : ℕ) (r r' : ℕ → F2), (∀ s < k, r s = r' s) →
      stv (opAt gl r) φ k = stv (opAt gl r') φ k
  | 0, _, _, _ => rfl
  | k + 1, r, r', h => by
    simp only [stv, opAt, gk]
    rw [stv_congr gl φ k r r' fun s hs => h s (by omega),
      instrAt_guard_congr gl k fun s hs => h s (by omega), h k (by omega)]

/-- The product of the matrices of the first `m` gates of `gl`, the first gate rightmost. -/
noncomputable def wordMat (gl : List (MagicRealize.RGate ι)) (m : ℕ) :
    Matrix (ι → F2) (ι → F2) ℂ :=
  ((gl.take m).reverse.map MagicRealize.RGate.mat).prod

/-- Every gate is unitary. -/
theorem mat_mem_unitaryGroup (g : MagicRealize.RGate ι) :
    g.mat ∈ Matrix.unitaryGroup (ι → F2) ℂ := by
  cases g with
  | had q => exact Clifford.hadamard_mem_unitaryGroup q
  | t q => exact Clifford.rot_mem_unitaryGroup _ q
  | tdg q => exact Clifford.rot_mem_unitaryGroup _ q
  | cx c u h => exact Clifford.cnot_mem_unitaryGroup h

/-- The matrix of a word is unitary. -/
theorem wordMat_mem_unitaryGroup (gl : List (MagicRealize.RGate ι)) (m : ℕ) :
    wordMat gl m ∈ Matrix.unitaryGroup (ι → F2) ℂ :=
  Submonoid.list_prod_mem _ fun M hM => by
    obtain ⟨g, -, rfl⟩ := List.mem_map.mp hM
    exact mat_mem_unitaryGroup g

omit [DecidableEq ι] in
/-- The basis vector `|0…0⟩` of the data qubits as a product. -/
theorem prod_ketZero (v : ι → F2) :
    ∏ i, GateTeleportation.ketZero (v i) = (Pi.single 0 1 : (ι → F2) → ℂ) v := by
  by_cases hv : v = 0
  · subst hv; simp [GateTeleportation.ketZero]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    have hi' : v i ≠ 0 := hi
    rw [Pi.single_eq_of_ne hv]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [GateTeleportation.ketZero, hi'])

omit [DecidableEq ι] in
/-- The positions of distinct qubits are distinct. -/
theorem idx_injective : Function.Injective (idx (ι := ι)) := fun _ _ h =>
  (Fintype.equivFin ι).injective (Fin.ext h)

omit [DecidableEq ι] in
/-- The position of the qubit at position `k`. -/
@[simp] theorem idx_symm (k : ℕ) (hk : k < Fintype.card ι) :
    idx ((Fintype.equivFin ι).symm ⟨k, hk⟩) = k := by
  simp [idx]

/-- **The resets of the data qubits**: after the first `k` steps, the qubits at the positions
before `k` are in `|0⟩`, and the state is the initial state with their bits replaced by the
records. -/
theorem stv_init (gl : List (MagicRealize.RGate ι)) (r : ℕ → F2) (φ : (Option ι → F2) → ℂ) :
    ∀ k ≤ Fintype.card ι, ∀ u, stv (opAt gl r) φ k u =
      (∏ i, if idx i < k then GateTeleportation.ketZero (u (some i)) else 1) *
        φ (fun q => Option.elim q (u none) fun i => if idx i < k then r (idx i) else u (some i))
  | 0, _, u => by
    simp only [stv, not_lt_zero, ↓reduceIte, Finset.prod_const_one, one_mul]
    congr 1
    funext q
    cases q <;> rfl
  | k + 1, hk, u => by
    have hk' : k < Fintype.card ι := hk
    set i0 := (Fintype.equivFin ι).symm ⟨k, hk'⟩
    have hi0 : idx i0 = k := idx_symm k hk'
    have hop : opAt gl r k = resetOp (some i0) GateTeleportation.ketZero (r k) := by
      simp only [opAt, instrAt, hk', ↓reduceDIte, gk_ug, LInstr.kraus, PrepState.vec, i0]
    rw [stv, hop, resetOp_mulVec, stv_init gl r φ k (by omega)]
    have hfar : ∀ i, i ≠ i0 → idx i ≠ k ∧ (some i : Option ι) ≠ some i0 := fun i hne =>
      ⟨fun h => hne (idx_injective (h.trans hi0.symm)), by simpa using hne⟩
    have hprod : ∏ i, (if idx i < k + 1 then GateTeleportation.ketZero (u (some i)) else 1) =
        GateTeleportation.ketZero (u (some i0)) * ∏ i, (if idx i < k then
          GateTeleportation.ketZero (Function.update u (some i0) (r k) (some i)) else 1) := by
      rw [Fintype.prod_eq_mul_prod_compl i0, Fintype.prod_eq_mul_prod_compl i0
        (f := fun i => if idx i < k then
          GateTeleportation.ketZero (Function.update u (some i0) (r k) (some i)) else 1)]
      simp only [hi0, lt_irrefl, ↓reduceIte, lt_add_one, one_mul]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      obtain ⟨hidx, hsome⟩ := hfar i (by simpa using hi)
      rw [Function.update_of_ne hsome]
      by_cases h : idx i < k
      · simp [h, Nat.lt_succ_of_lt h]
      · simp [h, show ¬ idx i < k + 1 by omega]
    have harg : (fun q => Option.elim q (Function.update u (some i0) (r k) none) fun i =>
        if idx i < k then r (idx i) else Function.update u (some i0) (r k) (some i)) =
        fun q => Option.elim q (u none) fun i =>
          if idx i < k + 1 then r (idx i) else u (some i) := by
      funext q
      cases q with
      | none => simp
      | some i =>
        by_cases hne : i = i0
        · subst hne; simp [hi0]
        · obtain ⟨hidx, hsome⟩ := hfar i hne
          simp only [Option.elim, Function.update_of_ne hsome]
          by_cases h : idx i < k
          · simp [h, Nat.lt_succ_of_lt h]
          · simp [h, show ¬ idx i < k + 1 by omega]
    rw [hprod, harg]
    ring

/-- After the resets, the data qubits are in `|0…0⟩`. -/
theorem stv_card (gl : List (MagicRealize.RGate ι)) (r : ℕ → F2) (φ : (Option ι → F2) → ℂ) :
    stv (opAt gl r) φ (Fintype.card ι) = tens (Pi.single 0 1)
      (fun w => φ (fun q => Option.elim q w fun i => r (idx i))) := by
  funext u
  rw [stv_init gl r φ _ le_rfl]
  simp only [idx_lt, ↓reduceIte, prod_ketZero, tens]

/-- Six steps of the vector. -/
theorem stv_add_six {V : Type*} [Fintype V] (B : ℕ → Matrix V V ℂ) (φ : V → ℂ) (o : ℕ) :
    stv B φ (o + 6) = B (o + 5) *ᵥ (B (o + 4) *ᵥ (B (o + 3) *ᵥ (B (o + 2) *ᵥ
      (B (o + 1) *ᵥ (B (o + 0) *ᵥ stv B φ o))))) := rfl

/-- **The gadgets realize the word in the Pauli frame**: after the resets and the first `m`
gadgets, the data are in `X^x Z^z U_m |0…0⟩` for the frame `(x, z)` of the records, `U_m` the
product of the first `m` gates. -/
theorem stv_gadgets (gl : List (MagicRealize.RGate ι)) (r : ℕ → F2)
    (φ : (Option ι → F2) → ℂ) : ∀ m ≤ gl.length, ∃ χ,
      stv (opAt gl r) φ (Fintype.card ι + 6 * m) =
        tens (pf (frame gl (Fintype.card ι) m r).1 (frame gl (Fintype.card ι) m r).2
          (wordMat gl m *ᵥ Pi.single 0 1)) χ
  | 0, _ => by
    simp only [mul_zero, add_zero, stv_card, frame, wordMat, List.take_zero, List.reverse_nil,
      List.map_nil, List.prod_nil, one_mulVec, pf_zero]
    exact ⟨_, rfl⟩
  | m + 1, hm => by
    have hm' : m < gl.length := hm
    obtain ⟨χ, hχ⟩ := stv_gadgets gl r φ m hm'.le
    have hop : ∀ j < 6, opAt gl r (Fintype.card ι + 6 * m + j) =
        gk (gadget (Fintype.card ι + 6 * m) (frame gl (Fintype.card ι) m) gl[m] j) r
          (r (Fintype.card ι + 6 * m + j)) := fun j hj => by
      have h1 : (Fintype.card ι + 6 * m + j - Fintype.card ι) / 6 = m := by omega
      have h2 : (Fintype.card ι + 6 * m + j - Fintype.card ι) % 6 = j := by omega
      simp only [opAt, instrAt, show ¬ Fintype.card ι + 6 * m + j < Fintype.card ι by omega,
        ↓reduceDIte, h1, h2, List.getElem?_eq_getElem hm']
    rw [show Fintype.card ι + 6 * (m + 1) = Fintype.card ι + 6 * m + 6 by ring, stv_add_six,
      hop 0 (by norm_num), hop 1 (by norm_num), hop 2 (by norm_num), hop 3 (by norm_num),
      hop 4 (by norm_num), hop 5 (by norm_num), hχ]
    obtain ⟨χ', hχ'⟩ := runGadget_eq (Fintype.card ι + 6 * m) (frame gl (Fintype.card ι) m)
      gl[m] r (wordMat gl m *ᵥ Pi.single 0 1) χ
    refine ⟨χ', ?_⟩
    have hU : wordMat gl (m + 1) = gl[m].mat * wordMat gl m := by
      rw [wordMat, wordMat, List.take_add_one, List.getElem?_eq_getElem hm']
      simp only [Option.toList_some, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.map_cons, List.prod_cons]
    have hF : frame gl (Fintype.card ι) (m + 1) r =
        step gl[m] (Fintype.card ι + 6 * m) r (frame gl (Fintype.card ι) m r) := by
      simp [frame, List.getElem?_eq_getElem hm']
    rw [hU, hF, ← mulVec_mulVec, ← hχ']
    rfl

/-- **The final measurements of the data qubits**: after the `j` first `Z` measurements of the
data qubits, the vector is that before them times the indicator that the measured bits are the
records. -/
theorem stv_final (gl : List (MagicRealize.RGate ι)) (r : ℕ → F2) (φ : (Option ι → F2) → ℂ) :
    ∀ j ≤ Fintype.card ι, ∀ u, stv (opAt gl r) φ (Fintype.card ι + 6 * gl.length + j) u =
      (∏ i, if idx i < j then
        (if u (some i) = r (Fintype.card ι + 6 * gl.length + idx i) then 1 else 0) else 1) *
        stv (opAt gl r) φ (Fintype.card ι + 6 * gl.length) u
  | 0, _, u => by simp
  | j + 1, hj, u => by
    have hj' : j < Fintype.card ι := hj
    set i0 := (Fintype.equivFin ι).symm ⟨j, hj'⟩
    have hi0 : idx i0 = j := idx_symm j hj'
    have hop : opAt gl r (Fintype.card ι + 6 * gl.length + j) =
        zProj (Pi.single (some i0) 1) (r (Fintype.card ι + 6 * gl.length + j)) := by
      have hnone : gl[(Fintype.card ι + 6 * gl.length + j - Fintype.card ι) / 6]? = none :=
        List.getElem?_eq_none (by omega)
      simp only [opAt, instrAt, show ¬ Fintype.card ι + 6 * gl.length + j < Fintype.card ι by omega,
        ↓reduceDIte, hnone]
      split_ifs with h'
      · have hfin : (⟨_, h'⟩ : Fin (Fintype.card ι)) = ⟨j, hj'⟩ := Fin.ext (by simp)
        rw [hfin, gk_ug]
        rfl
      · omega
    have hsum : ∑ k, (Pi.single (some i0) 1 : Option ι → F2) k * u k = u (some i0) := by
      simp [Pi.single_apply]
    rw [show Fintype.card ι + 6 * gl.length + (j + 1) =
      Fintype.card ι + 6 * gl.length + j + 1 by ring, stv, hop, zProj_mulVec, hsum,
      stv_final gl r φ j (by omega) u, ← mul_assoc]
    congr 1
    rw [Fintype.prod_eq_mul_prod_compl i0 (f := fun i => if idx i < j + 1 then
        (if u (some i) = r (Fintype.card ι + 6 * gl.length + idx i) then 1 else 0) else 1),
      Fintype.prod_eq_mul_prod_compl i0 (f := fun i => if idx i < j then
        (if u (some i) = r (Fintype.card ι + 6 * gl.length + idx i) then 1 else 0) else 1)]
    simp only [hi0, lt_irrefl, ↓reduceIte, lt_add_one, one_mul]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have hidx : idx i ≠ j := fun h =>
      (by simpa using hi : i ≠ i0) (idx_injective (h.trans hi0.symm))
    by_cases h : idx i < j
    · simp [h, Nat.lt_succ_of_lt h]
    · simp [h, show ¬ idx i < j + 1 by omega]

/-- **The weight of a record word**: the squared norm of the final vector is the Born weight of
the bits read (measured bits plus the `X` part of the frame) times the squared norm of the vector
before the final measurements. -/
theorem vecNormSq_stv_final (gl : List (MagicRealize.RGate ι)) (r : ℕ → F2)
    (φ : (Option ι → F2) → ℂ) :
    vecNormSq (stv (opAt gl r) φ (Fintype.card ι + 6 * gl.length + Fintype.card ι)) =
      Complex.normSq ((wordMat gl gl.length *ᵥ Pi.single 0 1) (fun i =>
        r (Fintype.card ι + 6 * gl.length + idx i) +
          (frame gl (Fintype.card ι) gl.length r).1 i)) *
      vecNormSq (stv (opAt gl r) φ (Fintype.card ι + 6 * gl.length)) := by
  obtain ⟨χ, hχ⟩ := stv_gadgets gl r φ gl.length le_rfl
  set W := wordMat gl gl.length *ᵥ Pi.single 0 1
  set x := (frame gl (Fintype.card ι) gl.length r).1
  set z := (frame gl (Fintype.card ι) gl.length r).2
  set m' : ι → F2 := fun i => r (Fintype.card ι + 6 * gl.length + idx i)
  have hW : vecNormSq W = 1 := by
    rw [vecNormSq_mulVec_of_mem_unitaryGroup (wordMat_mem_unitaryGroup _ _)]
    simp [vecNormSq, Pi.single_apply]
  have hfin : ∀ u, stv (opAt gl r) φ (Fintype.card ι + 6 * gl.length + Fintype.card ι) u =
      (if (fun i => u (some i)) = m' then 1 else 0) * tens (pf x z W) χ u := by
    intro u
    rw [stv_final gl r φ _ le_rfl u, hχ]
    simp only [idx_lt, ↓reduceIte, Finset.prod_boole, funext_iff, m', Finset.mem_univ,
      forall_const]
  let e := (Equiv.piOptionEquivProd (β := fun _ : Option ι => F2)).symm
  have hsplit := Fintype.sum_equiv e
    (fun p => (if p.2 = m' then 1 else 0) * (Complex.normSq (pf x z W p.2) *
      Complex.normSq (χ p.1)))
    (fun u => Complex.normSq
      (stv (opAt gl r) φ (Fintype.card ι + 6 * gl.length + Fintype.card ι) u)) fun p => by
      rw [hfin]
      by_cases h : p.2 = m' <;> simp [h, e, tens, Complex.normSq_mul]
  rw [hχ, vecNormSq_tens, vecNormSq_pf, hW, one_mul, vecNormSq, ← hsplit,
    Fintype.sum_prod_type]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    ← Finset.mul_sum, pf, Complex.normSq_mul, normSq_ch]
  rfl

/-- **The program of the word `gl`**: the resets of the data qubits, the gadgets of the gates,
the `Z` measurements of the data qubits. -/
noncomputable def prog (gl : List (MagicRealize.RGate ι)) : List (GInstr (Option ι)) :=
  List.ofFn fun t : Fin (Fintype.card ι + 6 * gl.length + Fintype.card ι) => instrAt gl t

/-- The length of the program. -/
theorem length_prog (gl : List (MagicRealize.RGate ι)) :
    (prog gl).length = Fintype.card ι + 6 * gl.length + Fintype.card ι := List.length_ofFn

/-- A word of records continued by zero. -/
def ext {n : ℕ} (l : Fin n → F2) : ℕ → F2 := fun s => if h : s < n then l ⟨s, h⟩ else 0

/-- The operator of a step of the program is the operator `opAt` on the continued records. -/
theorem progOp_prog (gl : List (MagicRealize.RGate ι)) (t : Fin (prog gl).length)
    (l : Fin (prog gl).length → F2) : progOp (prog gl) t l = opAt gl (ext l) t := by
  have hget : (prog gl).get t = instrAt gl t := by
    rw [List.get_eq_getElem]
    simp only [prog, List.getElem_ofFn]
  have hpast : (instrAt gl t).guard (pastRec t l) = (instrAt gl t).guard (ext l) :=
    instrAt_guard_congr gl t fun s hs => by simp [pastRec, ext, hs, hs.trans t.isLt]
  simp only [progOp, opAt, gk, hget, hpast, ext, t.isLt, ↓reduceDIte]

/-- The output of the program: the measured bits of the data qubits plus the `X` part of the
final frame. -/
noncomputable def outFn (gl : List (MagicRealize.RGate ι)) (l : Fin (prog gl).length → F2) :
    ι → F2 := fun i =>
  ext l (Fintype.card ι + 6 * gl.length + idx i) +
    (frame gl (Fintype.card ι) gl.length (ext l)).1 i

/-- The splitting of a word of records into the records before the final measurements and the
final measured bits. -/
noncomputable def splitEquiv {n K : ℕ} (hn : n = K + Fintype.card ι) :
    (Fin n → F2) ≃ (Fin K → F2) × (ι → F2) where
  toFun l := (fun s => l ⟨s, by omega⟩, fun i => l ⟨K + idx i, by have := idx_lt i; omega⟩)
  invFun pm t := if h : (t : ℕ) < K then pm.1 ⟨t, h⟩ else
    pm.2 ((Fintype.equivFin ι).symm ⟨t - K, by omega⟩)
  left_inv l := funext fun t => by
    by_cases h : (t : ℕ) < K
    · simp [h]
    · simp only [h, ↓reduceDIte]
      congr 1
      ext
      simp [idx]
      omega
  right_inv pm := by
    refine Prod.ext (funext fun s => by simp) (funext fun i => ?_)
    have : ¬ K + idx i < K := by omega
    simp only [this, ↓reduceDIte]
    exact congrArg pm.2 (by rw [Equiv.symm_apply_eq]; ext; simp [idx])

/-- **The law of the output of the program** is the Born law of the word applied to `|0…0⟩`,
from every normalized initial state. -/
theorem progLaw_prog (gl : List (MagicRealize.RGate ι)) (φ : (Option ι → F2) → ℂ)
    (hφ : vecNormSq φ = 1) (x : ι → F2) :
    progLaw (prog gl) (outFn gl) φ x =
      Complex.normSq ((wordMat gl gl.length *ᵥ Pi.single 0 1) x) := by
  set W := wordMat gl gl.length *ᵥ Pi.single 0 1
  have hn : (prog gl).length = Fintype.card ι + 6 * gl.length + Fintype.card ι := length_prog gl
  let e := splitEquiv (ι := ι) hn
  let A : (Fin (Fintype.card ι + 6 * gl.length) → F2) → ℝ := fun p =>
    vecNormSq (stv (opAt gl (ext p)) φ (Fintype.card ι + 6 * gl.length))
  let X : (Fin (Fintype.card ι + 6 * gl.length) → F2) → ι → F2 := fun p =>
    (frame gl (Fintype.card ι) gl.length (ext p)).1
  have hext : ∀ l, ∀ s < Fintype.card ι + 6 * gl.length, ext l s = ext (e l).1 s := fun l s hs => by
    simp [ext, e, splitEquiv, hs, show s < (prog gl).length by omega]
  have hlast : ∀ l i, ext l (Fintype.card ι + 6 * gl.length + idx i) = (e l).2 i := fun l i => by
    have := idx_lt i
    simp [ext, e, splitEquiv,
      show Fintype.card ι + 6 * gl.length + idx i < (prog gl).length by omega]
  have hterm : ∀ l, vecNormSq (runProd _ (progOp (prog gl)) l *ᵥ φ) =
      Complex.normSq (W ((e l).2 + X (e l).1)) * A (e l).1 := fun l => by
    rw [runProd_mulVec_eq φ l (opAt gl (ext l)) _ _ fun t => progOp_prog gl t l,
      congrArg (stv (opAt gl (ext l)) φ) hn, vecNormSq_stv_final, stv_congr gl φ _ _ _ (hext l),
      frame_congr gl (Fintype.card ι) _ _ _ (hext l)]
    congr 3
    funext i
    rw [hlast]
    rfl
  have hout : ∀ l, outFn gl l = (e l).2 + X (e l).1 := fun l => by
    funext i
    simp only [outFn, hlast]
    rw [frame_congr gl (Fintype.card ι) _ _ _ (hext l)]
    rfl
  have hW : ∑ v, Complex.normSq (W v) = 1 := by
    rw [← vecNormSq, vecNormSq_mulVec_of_mem_unitaryGroup (wordMat_mem_unitaryGroup _ _)]
    simp [vecNormSq, Pi.single_apply]
  have hsumW : ∀ c : ι → F2, ∑ m, Complex.normSq (W (m + c)) = 1 := fun c =>
    (Fintype.sum_equiv (Equiv.addRight c) _ _ fun _ => rfl).trans hW
  have htot : ∑ p, A p = 1 := by
    have h := sum_vecNormSq_progOp (prog gl) φ
    rw [hφ] at h
    rw [← h, Fintype.sum_equiv e _ (fun pm => Complex.normSq (W (pm.2 + X pm.1)) * A pm.1)
      hterm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp only
    rw [← Finset.sum_mul, hsumW, one_mul]
  have hcond : ∀ (m c : ι → F2), (m + c = x) ↔ (m = x + c) := fun m c => by
    constructor <;> rintro rfl <;> rw [add_assoc, F2.vec_add_self, add_zero]
  unfold progLaw
  rw [Finset.sum_filter, Fintype.sum_equiv e _ (fun pm => if pm.2 + X pm.1 = x then
    Complex.normSq (W (pm.2 + X pm.1)) * A pm.1 else 0) fun l => by rw [hout, hterm],
    Fintype.sum_prod_type]
  simp only [hcond, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, add_assoc,
    F2.vec_add_self, add_zero, ← Finset.mul_sum, htot, mul_one]

end LogicalCompile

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
  refine ⟨LogicalCompile.prog gl, LogicalCompile.outFn gl, ?_, fun φ hφ x => ?_⟩
  · rw [LogicalCompile.length_prog]
    omega
  · rw [LogicalCompile.progLaw_prog gl φ hφ x, LogicalCompile.wordMat, List.take_length]
    simp [CompilingBudget.born, CompilingBudget.circuitOut, Complex.normSq_eq_norm_sq]

end SurfaceComputation
