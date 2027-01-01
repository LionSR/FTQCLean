/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.HierarchyLevels
import FTQCLean.FT.Transversal.Limits.BravyiKoenig2D
import FTQCLean.FT.Transversal.Limits.BravyiKoenigHigher
import FTQCLean.FT.Transversal.Limits.LogicalHierarchyBridge
import FTQCLean.Stabilizer.Hilbert.Encoder

/-!
# The logical hierarchy is the Clifford hierarchy of the encoded qubits

Let `W` be an encoder of a code `Q` (an isometry onto `Q`). A unitary `V` preserving `Q` acts
on the logical space as the unitary `V̄ = W† V W`, and `V W = W V̄`. If the logical Pauli
operators `𝓟` act through `W` exactly as the Pauli operators of the logical qubits, then `V` is
at level `k` of the logical hierarchy of `Q` if and only if `V̄` is at level `k` of the Clifford
hierarchy of the logical qubits (`BravyiKoenig.logicalLevel_iff_mem_hierarchy`).

For a stabilizer code with a logical frame `L` and an encoded zero state `z`, the encoder of
Gottesman's Section 3.4.2 has this property, so the logical hierarchy of `S` relative to its
normalizer is the Clifford hierarchy of the encoded qubits
(`BravyiKoenig.logicalLevel_iff_mem_hierarchy_encoder`). In particular the Bravyi–König theorem
for two-dimensional codes says that locality-preserving logical gates act on the encoded qubits
as Clifford unitaries (`BravyiKoenig.Grid.logicalU_mem_clifford_of_isLocal2D`).

## Main results

* `BravyiKoenig.mul_encoder_of_preserves`: `V W = W (W† V W)` for `V` preserving the code.
* `BravyiKoenig.logicalLevel_iff_mem_hierarchy`: the abstract equivalence.
* `BravyiKoenig.logicalLevel_iff_mem_hierarchy_encoder`: the equivalence for stabilizer codes.
* `BravyiKoenig.not_dense_logicalActions_of_correctsErasure_list`,
  `BravyiKoenig.Grid.not_dense_logicalActions_of_isLocal2D`: **no universality from local
  gates.** The logical actions of the locality-preserving logical gates lie in a fixed level of
  the Clifford hierarchy, which is not dense in the logical unitary group
  (`Clifford.hierarchy_not_dense`); on a two-dimensional code they are Clifford unitaries.
-/

open Matrix

namespace BravyiKoenig

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : Type*} [Fintype m] [DecidableEq m]
  {Q : QCode (ι → F2)}

/-- The logical action `W† V W` of an operator `V` through the encoder `W`. -/
def logicalBar (E : Encoder Q m) (V : QubitOp ι) : Matrix m m ℂ :=
  E.toMatrixᴴ * V * E.toMatrix

variable (E : Encoder Q m)

/-- An operator preserving the code acts on encoded states through its logical action. -/
theorem mul_encoder_of_preserves {V : QubitOp ι} (hV : Preserves Q V) :
    V * E.toMatrix = E.toMatrix * logicalBar E V := by
  refine Matrix.mulVecLin_injective (LinearMap.ext fun x => ?_)
  rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec]
  obtain ⟨y, hy⟩ := E.exists_eq_mulVec (hV _ (E.mulVec_mem x))
  rw [← hy, logicalBar, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, ← hy, Matrix.mulVec_mulVec y E.toMatrixᴴ E.toMatrix, E.isometry,
    Matrix.one_mulVec]

theorem logicalBar_mul {A B : QubitOp ι} (hB : Preserves Q B) :
    logicalBar E (A * B) = logicalBar E A * logicalBar E B := by
  calc E.toMatrixᴴ * (A * B) * E.toMatrix = E.toMatrixᴴ * A * (B * E.toMatrix) := by
        simp only [Matrix.mul_assoc]
    _ = E.toMatrixᴴ * A * (E.toMatrix * logicalBar E B) := by
        rw [mul_encoder_of_preserves E hB]
    _ = logicalBar E A * logicalBar E B := by
        simp only [logicalBar, Matrix.mul_assoc]

theorem logicalBar_conjTranspose (A : QubitOp ι) :
    logicalBar E Aᴴ = (logicalBar E A)ᴴ := by
  simp only [logicalBar, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

theorem logicalBar_one : logicalBar E (1 : QubitOp ι) = 1 := by
  rw [logicalBar, Matrix.mul_one, E.isometry]

theorem logicalBar_gcomm {A B : QubitOp ι} (hA : IsLogical Q A) (hB : IsLogical Q B) :
    logicalBar E (gcomm A B) =
      logicalBar E A * logicalBar E B * (logicalBar E A)ᴴ * (logicalBar E B)ᴴ := by
  rw [gcomm, logicalBar_mul E hB.preserves_conjTranspose,
    logicalBar_mul E hA.preserves_conjTranspose, logicalBar_mul E hB.preserves,
    logicalBar_conjTranspose, logicalBar_conjTranspose]

/-- The logical action of a logical unitary is unitary. -/
theorem logicalBar_mem_unitaryGroup {V : QubitOp ι} (hV : IsLogical Q V) :
    logicalBar E V ∈ Matrix.unitaryGroup m ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    ← logicalBar_conjTranspose, ← logicalBar_mul E hV.preserves,
    ← Matrix.star_eq_conjTranspose, Unitary.star_mul_self_of_mem hV.unitary, logicalBar_one]

/-- The logical action as an element of the unitary group. -/
def logicalU {V : QubitOp ι} (hV : IsLogical Q V) : Matrix.unitaryGroup m ℂ :=
  ⟨logicalBar E V, logicalBar_mem_unitaryGroup E hV⟩

/-- A logical unitary acts on the code as a scalar exactly when its logical action is that
scalar. -/
theorem forall_mulVec_eq_smul_iff {V : QubitOp ι} (hV : Preserves Q V) (c : ℂ) :
    (∀ ψ ∈ Q, V *ᵥ ψ = c • ψ) ↔ logicalBar E V = c • 1 := by
  constructor
  · intro h
    have hVW : V * E.toMatrix = c • E.toMatrix := by
      refine Matrix.mulVecLin_injective (LinearMap.ext fun x => ?_)
      rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec,
        h _ (E.mulVec_mem x), Matrix.smul_mulVec]
    rw [logicalBar, Matrix.mul_assoc, hVW, Matrix.mul_smul, E.isometry]
  · intro h ψ hψ
    obtain ⟨y, rfl⟩ := E.exists_eq_mulVec hψ
    rw [Matrix.mulVec_mulVec, mul_encoder_of_preserves E hV, h, ← Matrix.mulVec_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul]

variable {lam : Type*} [Fintype lam] [DecidableEq lam]

/-- **The logical hierarchy is the Clifford hierarchy of the encoded qubits.** Suppose the
logical operators `𝓟` act through the encoder `E` as Pauli operators of the logical qubits, and
every Pauli operator of the logical qubits arises this way. Then a logical unitary `V` is at
level `k` of the logical hierarchy exactly when its logical action `W† V W` lies in the `k`-th
level of the Clifford hierarchy. -/
theorem logicalLevel_iff_mem_hierarchy (E : Encoder Q (lam → F2)) {𝓟 : Set (QubitOp ι)}
    (h𝓟 : ∀ P ∈ 𝓟, IsLogical Q P)
    (hbar : ∀ P ∈ 𝓟, ∃ P' : Pauli lam, logicalBar E P = Pauli.toMatrix P')
    (hsurj : ∀ P' : Pauli lam, ∃ P ∈ 𝓟, logicalBar E P = Pauli.toMatrix P') :
    ∀ (k : ℕ) {V : QubitOp ι} (hV : IsLogical Q V),
      LogicalLevel Q 𝓟 k V ↔ logicalU E hV ∈ Clifford.hierarchy lam k
  | 0, V, hV => by
    rw [logicalLevel_zero, Clifford.mem_hierarchy_zero_iff]
    exact exists_congr fun c => forall_mulVec_eq_smul_iff E hV.preserves c
  | k + 1, V, hV => by
    rw [logicalLevel_succ, Clifford.mem_hierarchy_succ_iff_commutator]
    constructor
    · intro h P'
      obtain ⟨P, hP, hPP'⟩ := hsurj P'
      have := (logicalLevel_iff_mem_hierarchy E h𝓟 hbar hsurj k (hV.gcomm (h𝓟 P hP))).1
        (h P hP)
      convert this using 1
      refine Subtype.ext ?_
      change _ = logicalBar E (gcomm V P)
      rw [logicalBar_gcomm E hV (h𝓟 P hP), hPP']
      rfl
    · intro h P hP
      obtain ⟨P', hPP'⟩ := hbar P hP
      refine (logicalLevel_iff_mem_hierarchy E h𝓟 hbar hsurj k (hV.gcomm (h𝓟 P hP))).2 ?_
      convert h P' using 1
      refine Subtype.ext ?_
      change logicalBar E (gcomm V P) = _
      rw [logicalBar_gcomm E hV (h𝓟 P hP), hPP']
      rfl

/-! ### Stabilizer codes -/

section Stabilizer

open StabCode Pauli

variable {S : StabCode ι} (L : S.LogicalFrame lam) (z : L.ZeroState)

/-- An element of the normalizer acts through the encoder as the logical Pauli operator it
performs. -/
theorem logicalBar_toMatrix_normalizer (N : S.normalizer) :
    logicalBar (L.encoder z) (toMatrix (N : Pauli ι)) = toMatrix (L.logicalHom N) := by
  change (L.encoderMatrix z)ᴴ * toMatrix (N : Pauli ι) * L.encoderMatrix z = _
  rw [Matrix.mul_assoc, L.toMatrix_mul_encoderMatrix z N, ← Matrix.mul_assoc,
    L.conjTranspose_encoderMatrix_mul_self z, Matrix.one_mul]

/-- **The logical hierarchy of a stabilizer code is the Clifford hierarchy of its encoded
qubits.** A logical unitary `V` of the stabilizer code `S` is at level `k` of the logical
hierarchy relative to the normalizer exactly when its action `W† V W` on the encoded qubits, for
the encoder `W` of a logical frame and an encoded zero state, is in the `k`-th level of the
Clifford hierarchy. -/
theorem logicalLevel_iff_mem_hierarchy_encoder (k : ℕ) {V : QubitOp ι}
    (hV : IsLogical S.codeSpace V) :
    LogicalLevel S.codeSpace (logicalPaulis S) k V ↔
      logicalU (L.encoder z) hV ∈ Clifford.hierarchy lam k := by
  refine logicalLevel_iff_mem_hierarchy (L.encoder z) isLogical_of_mem_logicalPaulis ?_ ?_ k hV
  · rintro _ ⟨N, hN, rfl⟩
    exact ⟨_, logicalBar_toMatrix_normalizer L z ⟨N, hN⟩⟩
  · intro P'
    refine ⟨_, ⟨_, L.toHom_mem_normalizer P', rfl⟩, ?_⟩
    rw [logicalBar_toMatrix_normalizer L z ⟨_, L.toHom_mem_normalizer P'⟩, L.logicalHom_toHom]

/-- A logical unitary at level two of the logical hierarchy acts on the encoded qubits as a
Clifford unitary. -/
theorem logicalU_mem_clifford_of_logicalLevel_two {V : QubitOp ι} (hV : IsLogical S.codeSpace V)
    (h : LogicalLevel S.codeSpace (logicalPaulis S) 2 V) :
    logicalU (L.encoder z) hV ∈ Clifford lam := by
  rw [← Clifford.mem_hierarchy_two_iff]
  exact (logicalLevel_iff_mem_hierarchy_encoder L z 2 hV).1 h

theorem logicalU_mul {U V : QubitOp ι} (hU : IsLogical S.codeSpace U)
    (hV : IsLogical S.codeSpace V) :
    logicalU (L.encoder z) (hU.mul hV) = logicalU (L.encoder z) hU * logicalU (L.encoder z) hV :=
  Subtype.ext (logicalBar_mul (L.encoder z) hV.preserves)

theorem logicalU_conjTranspose {U : QubitOp ι} (hU : IsLogical S.codeSpace U) :
    logicalU (L.encoder z) hU.conjTranspose = (logicalU (L.encoder z) hU)⁻¹ :=
  Subtype.ext (logicalBar_conjTranspose (L.encoder z) U)

end Stabilizer

section Group

variable {S : StabCode ι}

/-- Level two of the logical hierarchy of a stabilizer code, through any logical frame, is the
Clifford group of the encoded qubits. -/
theorem logicalLevel_two_iff_mem_clifford {U : QubitOp ι} (hU : IsLogical S.codeSpace U)
    (L : S.LogicalFrame lam) (z : L.ZeroState) :
    LogicalLevel S.codeSpace (logicalPaulis S) 2 U ↔ logicalU (L.encoder z) hU ∈ Clifford lam := by
  rw [logicalLevel_iff_mem_hierarchy_encoder L z 2 hU, Clifford.mem_hierarchy_two_iff]

/-- **The logical Clifford gates form a group**: a product of logical gates at level two of the
logical hierarchy is at level two. -/
theorem LogicalLevel.two_mul {U V : QubitOp ι} (hU : IsLogical S.codeSpace U)
    (hV : IsLogical S.codeSpace V) (h₁ : LogicalLevel S.codeSpace (logicalPaulis S) 2 U)
    (h₂ : LogicalLevel S.codeSpace (logicalPaulis S) 2 V) :
    LogicalLevel S.codeSpace (logicalPaulis S) 2 (U * V) := by
  obtain ⟨L⟩ := S.exists_logicalFrame
  obtain ⟨z⟩ := L.nonempty_zeroState
  rw [logicalLevel_two_iff_mem_clifford hU L z] at h₁
  rw [logicalLevel_two_iff_mem_clifford hV L z] at h₂
  rw [logicalLevel_two_iff_mem_clifford (hU.mul hV) L z, logicalU_mul L z hU hV]
  exact mul_mem h₁ h₂

/-- The inverse of a logical Clifford gate is a logical Clifford gate. -/
theorem LogicalLevel.two_conjTranspose {U : QubitOp ι} (hU : IsLogical S.codeSpace U)
    (h : LogicalLevel S.codeSpace (logicalPaulis S) 2 U) :
    LogicalLevel S.codeSpace (logicalPaulis S) 2 Uᴴ := by
  obtain ⟨L⟩ := S.exists_logicalFrame
  obtain ⟨z⟩ := L.nonempty_zeroState
  rw [logicalLevel_two_iff_mem_clifford hU L z] at h
  rw [logicalLevel_two_iff_mem_clifford hU.conjTranspose L z, logicalU_conjTranspose L z hU]
  exact inv_mem h

end Group

/-- **Bravyi–König in two dimensions, on the encoded qubits.** On a two-dimensional range-`r`
local stabilizer code with `8 (5 r + 10 ρ + 1) r² < d`, every logical gate implemented by a
unitary spreading operators by at most `ρ` acts on the encoded qubits as a Clifford unitary. -/
theorem Grid.logicalU_mem_clifford_of_isLocal2D {L r d ρ : ℕ} {S : StabCode (Fin L × Fin L)}
    (hloc : BPT.IsLocal2D L r S) (hr : 1 ≤ r) (hd : S.DistGE d)
    (hdρ : 8 * (5 * r + 10 * ρ + 1) * r ^ 2 < d) (Lf : S.LogicalFrame lam) (z : Lf.ZeroState)
    {U : QubitOp (Fin L × Fin L)} (hUl : IsLogical S.codeSpace U)
      (hU : IsLocal U (ball BPT.dist2D ρ)) :
    logicalU (Lf.encoder z) hUl ∈ Clifford lam :=
  logicalU_mem_clifford_of_logicalLevel_two Lf z hUl
    (Grid.logicalLevel_two_of_isLocal2D hloc hr hd hdρ hUl hU)

/-! ### No universal gate set from locality-preserving gates -/

section NotDense

variable {S : StabCode ι} (Lf : S.LogicalFrame lam) (z : Lf.ZeroState)

/-- The logical actions, through the encoder of `Lf` and `z`, of the logical gates of `S`
implemented by locality-preserving unitaries with enlargement `enl`. -/
def logicalActions (enl : Finset ι → Finset ι) : Set (Matrix.unitaryGroup (lam → F2) ℂ) :=
  {W | ∃ (U : QubitOp ι) (hUl : IsLogical S.codeSpace U),
    IsLocal U enl ∧ logicalU (Lf.encoder z) hUl = W}

/-- **Bravyi–König non-universality.** If the regions `A₁, …, A_k` and the core region
`(A₁ᶜ)⁺ ∩ (A₂ᶜ)⁺⁺ ∩ ⋯` are correctable, the logical actions of the locality-preserving logical
gates lie in the `k`-th level of the Clifford hierarchy. -/
theorem logicalActions_subset_hierarchy {enl : Finset ι → Finset ι} (hmono : Monotone enl)
    (As : List (Finset ι)) (hAs : ∀ A ∈ As, S.CorrectsErasure A)
    (hcore : S.CorrectsErasure (core enl As Finset.univ)) :
    logicalActions Lf z enl ⊆ Clifford.hierarchy lam As.length := by
  rintro _ ⟨U, hUl, hU, rfl⟩
  exact (logicalLevel_iff_mem_hierarchy_encoder Lf z _ hUl).1
    (logicalLevel_of_correctsErasure_list hUl hU hmono As hAs hcore)

/-- **No universal gate set from locality-preserving logical gates.** Under the hypotheses of
`logicalActions_subset_hierarchy`, and with at least one encoded qubit, the logical actions of
the locality-preserving logical gates are not dense in the logical unitary group. -/
theorem not_dense_logicalActions_of_correctsErasure_list [Nonempty lam]
    {enl : Finset ι → Finset ι} (hmono : Monotone enl)
    (As : List (Finset ι)) (hAs : ∀ A ∈ As, S.CorrectsErasure A)
    (hcore : S.CorrectsErasure (core enl As Finset.univ)) :
    ¬ Dense (logicalActions Lf z enl) := fun hd =>
  Clifford.hierarchy_not_dense As.length
    (hd.mono (logicalActions_subset_hierarchy Lf z hmono As hAs hcore))

end NotDense

/-- **Two-dimensional codes: locality-preserving gates are Clifford and not universal.** On a
two-dimensional range-`r` local stabilizer code with `8 (5 r + 10 ρ + 1) r² < d` and at least one
encoded qubit, the logical actions of the logical gates implemented by unitaries spreading
operators by at most `ρ` are Clifford unitaries, and they are not dense in the logical unitary
group. -/
theorem Grid.not_dense_logicalActions_of_isLocal2D [Nonempty lam] {L r d ρ : ℕ}
    {S : StabCode (Fin L × Fin L)} (hloc : BPT.IsLocal2D L r S) (hr : 1 ≤ r) (hd : S.DistGE d)
    (hdρ : 8 * (5 * r + 10 * ρ + 1) * r ^ 2 < d) (Lf : S.LogicalFrame lam) (z : Lf.ZeroState) :
    ¬ Dense (logicalActions Lf z (ball BPT.dist2D ρ)) := by
  intro hdense
  refine Clifford.hierarchy_not_dense (ι := lam) 2 (hdense.mono ?_)
  rintro _ ⟨U, hUl, hU, rfl⟩
  rw [Clifford.mem_hierarchy_two_iff]
  exact Grid.logicalU_mem_clifford_of_isLocal2D hloc hr hd hdρ Lf z hUl hU

end BravyiKoenig
