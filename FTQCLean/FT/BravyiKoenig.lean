/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Schedule
import FTQCLean.Stabilizer.Hilbert.PauliBridge

/-!
# The Bravyi–König argument: locality-preserving logical gates and the Clifford hierarchy

A logical gate of a code implemented by a *locality-preserving* unitary `U` (one that maps every
operator supported on a set `S` of qubits to an operator supported on a fixed enlargement
`S⁺ ⊇ S`, as a constant-depth circuit does) is constrained by the geometry of the code: if the
logical Pauli operators can be pushed off suitable regions, the iterated group commutators of
`U` with logical Pauli operators end up supported on a *correctable* region, where they can
only act as scalars on the code. This file formalizes the operator-algebraic core of the
argument of Bravyi and König for one- and two-dimensional codes.

## The logical Clifford hierarchy

For a code `Q` and a set `𝓟` of logical operators (the logical Paulis), the *logical
hierarchy* is defined by group commutators on the code: level `0` consists of the operators
that act as scalars on the code, and `V` is at level `k + 1` when `V P V† P†` is at level `k`
for every `P ∈ 𝓟` (`BravyiKoenig.LogicalLevel`). Level `1` thus contains the logical Pauli
operators (up to phases) and level `2` the logical Clifford gates.

## Main results

* `BravyiKoenig.isSupportedOn_toMatrix_mul_conjTranspose`: conjugation by a Pauli matrix
  keeps the support of an operator.
* `BravyiKoenig.exists_smul_of_detectable`: an operator that preserves the code and is
  detectable acts on the code as a scalar.
* `BravyiKoenig.eqOn_gcomm`: the group commutator of logical unitaries depends only on their
  action on the code.
* `BravyiKoenig.isSupportedOn_gcomm_gcomm`: for a locality-preserving `U` and Pauli operators
  `P`, `R`, the double commutator `[[U, P], R]` is supported on `supp(P)⁺ ∩ supp(R)⁺⁺`.
* `BravyiKoenig.logicalLevel_one`: **one dimension** — if every logical Pauli has a
  representative `P'` with `supp(P')⁺` correctable, `U` is a logical Pauli up to phase.
* `BravyiKoenig.logicalLevel_two`: **two dimensions** — if every pair of logical Paulis has
  representatives `P'`, `R'` with `supp(P')⁺ ∩ supp(R')⁺⁺` correctable, `U` is a logical
  Clifford gate.
* `BravyiKoenig.logicalLevel_two_of_regions`: the geometric form: if every logical Pauli can be
  cleaned off a region `A` and off a region `B`, and `(Aᶜ)⁺ ∩ (Bᶜ)⁺⁺` is correctable, then `U`
  is a logical Clifford gate.
* `BravyiKoenig.exists_clean`: the Bravyi–Terhal cleaning lemma on the code space.
* `BravyiKoenig.logicalLevel_one_of_correctsErasure`,
  `BravyiKoenig.logicalLevel_two_of_correctsErasure`: for a stabilizer code, if `A` and `(Aᶜ)⁺`
  are correctable, a locality-preserving logical gate is a logical Pauli; if `A`, `B` and
  `(Aᶜ)⁺ ∩ (Bᶜ)⁺⁺` are correctable, it is a logical Clifford gate.
* `BravyiKoenig.logicalLevel_two_of_distGE`: the same when the three regions have fewer qubits
  than the distance.

Source: S. Bravyi and R. König, *Classification of topologically protected gates for local
stabilizer codes*, Phys. Rev. Lett. 110, 170503 (2013), arXiv:1206.1609; F. Pastawski and
B. Yoshida, *Fault-tolerant logical gates in quantum error-correcting codes*, Phys. Rev. A 91,
012305 (2015).
-/

open Matrix

namespace BravyiKoenig

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The operators on the qubits `ι`. -/
abbrev Op (ι : Type*) := Matrix (ι → F2) (ι → F2) ℂ

/-! ### Pauli conjugation keeps supports -/

/-- The part of a Pauli operator on the set `S`, with its phase. -/
def restr (S : Finset ι) (P : Pauli ι) : Pauli ι :=
  ⟨fun i => if i ∈ S then P.x i else 0, fun i => if i ∈ S then P.z i else 0, P.phase⟩

/-- The part of a Pauli operator off the set `S`, without phase. -/
def restrC (S : Finset ι) (P : Pauli ι) : Pauli ι :=
  ⟨fun i => if i ∈ S then 0 else P.x i, fun i => if i ∈ S then 0 else P.z i, 0⟩

theorem restr_mul_restrC (S : Finset ι) (P : Pauli ι) : restr S P * restrC S P = P := by
  have hd : (fun i => if i ∈ S then P.z i else 0) ⬝ᵥ (fun i => if i ∈ S then 0 else P.x i) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i ∈ S <;> simp [hi]
  ext i
  · change (if i ∈ S then P.x i else 0) + (if i ∈ S then 0 else P.x i) = P.x i
    by_cases hi : i ∈ S <;> simp [hi]
  · change (if i ∈ S then P.z i else 0) + (if i ∈ S then 0 else P.z i) = P.z i
    by_cases hi : i ∈ S <;> simp [hi]
  · change P.phase + 0 + F2.toPhase (_ ⬝ᵥ _) = P.phase
    rw [show (restr S P).z ⬝ᵥ (restrC S P).x = 0 from hd, map_zero, add_zero, add_zero]

theorem support_restr_subset (S : Finset ι) (P : Pauli ι) : (restr S P).support ⊆ S := by
  intro i hi
  rw [GenPauli.mem_support] at hi
  by_contra h
  simp [restr, h] at hi

theorem support_restrC_disjoint (S : Finset ι) (P : Pauli ι) : Disjoint (restrC S P).support S := by
  rw [Finset.disjoint_left]
  intro i hi hiS
  rw [GenPauli.mem_support] at hi
  simp [restrC, hiS] at hi

/-- **Conjugation by a Pauli matrix keeps supports.** -/
theorem isSupportedOn_toMatrix_mul_conjTranspose (P : Pauli ι) {A : Op ι} {S : Finset ι}
    (hA : ManyBody.IsSupportedOn A S) :
    ManyBody.IsSupportedOn (Pauli.toMatrix P * A * (Pauli.toMatrix P)ᴴ) S := by
  have hR := (Pauli.isSupportedOn_toMatrix (restr S P)).mono (support_restr_subset S P)
  have hC := Pauli.isSupportedOn_toMatrix (restrC S P)
  have hcomm : Pauli.toMatrix (restrC S P) * A = A * Pauli.toMatrix (restrC S P) :=
    hC.commute_of_disjoint hA (support_restrC_disjoint S P)
  have hCC : Pauli.toMatrix (restrC S P) * (Pauli.toMatrix (restrC S P))ᴴ = 1 :=
    Unitary.mul_star_self_of_mem (Pauli.toMatrix_mem_unitaryGroup _)
  have h : Pauli.toMatrix P * A * (Pauli.toMatrix P)ᴴ =
      Pauli.toMatrix (restr S P) * A * (Pauli.toMatrix (restr S P))ᴴ := by
    conv_lhs => rw [← restr_mul_restrC S P]
    rw [map_mul, Matrix.conjTranspose_mul]
    set R := Pauli.toMatrix (restr S P)
    set C := Pauli.toMatrix (restrC S P)
    calc R * C * A * (Cᴴ * Rᴴ) = R * (C * A) * Cᴴ * Rᴴ := by simp only [Matrix.mul_assoc]
      _ = R * (A * C) * Cᴴ * Rᴴ := by rw [hcomm]
      _ = R * A * (C * Cᴴ) * Rᴴ := by simp only [Matrix.mul_assoc]
      _ = R * A * Rᴴ := by rw [hCC, Matrix.mul_one]
  rw [h]
  exact (hR.mul hA).mul hR.conjTranspose

/-! ### Operators on a code -/

variable (Q : QCode (ι → F2))

/-- `A` maps the code into itself. -/
def Preserves (A : Op ι) : Prop := ∀ ψ ∈ Q, A *ᵥ ψ ∈ Q

/-- `A` and `B` act in the same way on the code. -/
def EqOn (A B : Op ι) : Prop := ∀ ψ ∈ Q, A *ᵥ ψ = B *ᵥ ψ

/-- A logical unitary: a unitary that maps the code into itself. -/
structure IsLogical (A : Op ι) : Prop where
  unitary : A ∈ Matrix.unitaryGroup (ι → F2) ℂ
  preserves : Preserves Q A

/-- The group commutator `A B A† B†`. -/
def gcomm (A B : Op ι) : Op ι := A * B * Aᴴ * Bᴴ

variable {Q}

/-- A unitary mapping the (finite-dimensional) code into itself maps it onto itself, so its
adjoint maps the code into itself as well. -/
theorem IsLogical.preserves_conjTranspose {A : Op ι} (hA : IsLogical Q A) :
    Preserves Q Aᴴ := by
  have hAA : Aᴴ * A = 1 := Unitary.star_mul_self_of_mem hA.unitary
  let f : Q →ₗ[ℂ] Q := A.mulVecLin.restrict fun ψ hψ => hA.preserves ψ hψ
  have hinj : Function.Injective f := by
    intro ψ φ h
    have h' : A *ᵥ (ψ : (ι → F2) → ℂ) = A *ᵥ φ := congrArg Subtype.val h
    have := congrArg (Aᴴ *ᵥ ·) h'
    simp only [mulVec_mulVec, hAA, one_mulVec] at this
    exact Subtype.ext this
  have hsurj : Function.Surjective f := LinearMap.injective_iff_surjective.mp hinj
  intro ψ hψ
  obtain ⟨φ, hφ⟩ := hsurj ⟨ψ, hψ⟩
  have h' : A *ᵥ (φ : (ι → F2) → ℂ) = ψ := congrArg Subtype.val hφ
  rw [← h', mulVec_mulVec, hAA, one_mulVec]
  exact φ.property

theorem IsLogical.conjTranspose {A : Op ι} (hA : IsLogical Q A) : IsLogical Q Aᴴ :=
  ⟨by rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem hA.unitary,
    hA.preserves_conjTranspose⟩

theorem IsLogical.mul {A B : Op ι} (hA : IsLogical Q A) (hB : IsLogical Q B) :
    IsLogical Q (A * B) :=
  ⟨Submonoid.mul_mem _ hA.unitary hB.unitary, fun ψ hψ => by
    rw [← mulVec_mulVec]
    exact hA.preserves _ (hB.preserves ψ hψ)⟩

theorem IsLogical.gcomm {A B : Op ι} (hA : IsLogical Q A) (hB : IsLogical Q B) :
    IsLogical Q (gcomm A B) :=
  ((hA.mul hB).mul hA.conjTranspose).mul hB.conjTranspose

/-- The adjoints of two logical unitaries that agree on the code agree on the code. -/
theorem EqOn.conjTranspose {A B : Op ι} (hA : IsLogical Q A) (hB : IsLogical Q B)
    (h : EqOn Q A B) : EqOn Q Aᴴ Bᴴ := by
  intro ψ hψ
  have hBB : B * Bᴴ = 1 := Unitary.mul_star_self_of_mem hB.unitary
  have hAA : Aᴴ * A = 1 := Unitary.star_mul_self_of_mem hA.unitary
  have hφ := hB.preserves_conjTranspose ψ hψ
  calc Aᴴ *ᵥ ψ = Aᴴ *ᵥ (B *ᵥ (Bᴴ *ᵥ ψ)) := by
        rw [show B *ᵥ (Bᴴ *ᵥ ψ) = ψ by rw [mulVec_mulVec, hBB, one_mulVec]]
    _ = Aᴴ *ᵥ (A *ᵥ (Bᴴ *ᵥ ψ)) := by rw [h _ hφ]
    _ = Bᴴ *ᵥ ψ := by rw [mulVec_mulVec, hAA, one_mulVec]

theorem EqOn.mul {A A' B B' : Op ι} (hB : Preserves Q B) (hA : EqOn Q A A')
    (hB' : EqOn Q B B') : EqOn Q (A * B) (A' * B') := by
  intro ψ hψ
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← hB' ψ hψ, hA _ (hB ψ hψ)]

/-- **The group commutator of logical unitaries depends only on their action on the code.** -/
theorem eqOn_gcomm {A A' B B' : Op ι} (hA : IsLogical Q A) (hA' : IsLogical Q A')
    (hB : IsLogical Q B) (hB' : IsLogical Q B') (h₁ : EqOn Q A A') (h₂ : EqOn Q B B') :
    EqOn Q (gcomm A B) (gcomm A' B') :=
  (((h₁.mul hB.preserves h₂).mul hA.preserves_conjTranspose
      (h₁.conjTranspose hA hA')).mul hB.preserves_conjTranspose
    (h₂.conjTranspose hB hB'))

/-- **A detectable operator that preserves the code acts on it as a scalar.** -/
theorem exists_smul_of_detectable {A : Op ι} (hA : A ∈ QCode.detectable Q)
    (hp : Preserves Q A) : ∃ c : ℂ, ∀ ψ ∈ Q, A *ᵥ ψ = c • ψ := by
  obtain ⟨c, hc⟩ := hA
  refine ⟨c, fun ψ hψ => ?_⟩
  have hv : A *ᵥ ψ - c • ψ ∈ Q := Q.sub_mem (hp ψ hψ) (Q.smul_mem c hψ)
  have h0 : star (A *ᵥ ψ - c • ψ) ⬝ᵥ (A *ᵥ ψ - c • ψ) = 0 := by
    rw [dotProduct_sub, dotProduct_smul, hc _ hv ψ hψ, smul_eq_mul, sub_self]
  exact sub_eq_zero.mp (Matrix.star_dotProduct_self_eq_zero.mp h0)

/-! ### The logical Clifford hierarchy -/

/-- The logical hierarchy of a code `Q` relative to a set `𝓟` of logical operators: level `0`
is the operators acting on the code as scalars, and `V` is at level `k + 1` when its group
commutator with every member of `𝓟` is at level `k`. -/
def LogicalLevel (Q : QCode (ι → F2)) (𝓟 : Set (Op ι)) : ℕ → Op ι → Prop
  | 0, V => ∃ c : ℂ, ∀ ψ ∈ Q, V *ᵥ ψ = c • ψ
  | k + 1, V => ∀ P ∈ 𝓟, LogicalLevel Q 𝓟 k (gcomm V P)

theorem logicalLevel_zero {𝓟 : Set (Op ι)} {V : Op ι} :
    LogicalLevel Q 𝓟 0 V ↔ ∃ c : ℂ, ∀ ψ ∈ Q, V *ᵥ ψ = c • ψ := Iff.rfl

theorem logicalLevel_succ {𝓟 : Set (Op ι)} {k : ℕ} {V : Op ι} :
    LogicalLevel Q 𝓟 (k + 1) V ↔ ∀ P ∈ 𝓟, LogicalLevel Q 𝓟 k (gcomm V P) := Iff.rfl

/-- Level `0` depends only on the action on the code. -/
theorem logicalLevel_zero_congr {𝓟 : Set (Op ι)} {V V' : Op ι} (h : EqOn Q V V')
    (hV : LogicalLevel Q 𝓟 0 V') : LogicalLevel Q 𝓟 0 V := by
  obtain ⟨c, hc⟩ := hV
  exact ⟨c, fun ψ hψ => by rw [h ψ hψ, hc ψ hψ]⟩

/-! ### Locality-preserving unitaries -/

/-- `U` is locality preserving with enlargement `enl`: conjugation by `U` and by `U†` maps
every operator supported on `S` to one supported on `enl S`, and `S ⊆ enl S`. -/
structure IsLocal (U : Op ι) (enl : Finset ι → Finset ι) : Prop where
  subset : ∀ S, S ⊆ enl S
  conj : ∀ (S : Finset ι) (A : Op ι), ManyBody.IsSupportedOn A S → ManyBody.IsSupportedOn (U * A *
      Uᴴ) (enl S)
  conj' : ∀ (S : Finset ι) (A : Op ι), ManyBody.IsSupportedOn A S → ManyBody.IsSupportedOn (Uᴴ * A *
      U) (enl S)

variable {U : Op ι} {enl : Finset ι → Finset ι}

/-- The commutator `[U, P]` of a locality-preserving `U` with a Pauli operator `P` is
supported on `supp(P)⁺`. -/
theorem IsLocal.isSupportedOn_gcomm (hU : IsLocal U enl) (P : Pauli ι) :
    ManyBody.IsSupportedOn (gcomm U (Pauli.toMatrix P)) (enl P.support) := by
  have hP := (Pauli.isSupportedOn_toMatrix P).mono (hU.subset P.support)
  exact (hU.conj _ _ (Pauli.isSupportedOn_toMatrix P)).mul hP.conjTranspose

/-- **Support of the double commutator.** For a locality-preserving `U` and Pauli operators
`P`, `R`, the double commutator `[[U, P], R]` is supported on `supp(P)⁺ ∩ supp(R)⁺⁺`. -/
theorem IsLocal.isSupportedOn_gcomm_gcomm (hU : IsLocal U enl) (P R : Pauli ι) :
    ManyBody.IsSupportedOn (gcomm (gcomm U (Pauli.toMatrix P)) (Pauli.toMatrix R))
      (enl P.support ∩ enl (enl R.support)) := by
  set p := Pauli.toMatrix P
  set r := Pauli.toMatrix R
  set K := gcomm U p
  have hK := hU.isSupportedOn_gcomm P
  refine ManyBody.IsSupportedOn.inter ?_ ?_
  · -- `[[K, R]] = K (R K† R†)`
    have h : gcomm K r = K * (r * Kᴴ * rᴴ) := by
      simp only [gcomm, Matrix.mul_assoc]
    rw [h]
    exact hK.mul (isSupportedOn_toMatrix_mul_conjTranspose R hK.conjTranspose)
  · -- `K R K† = U (P (U† (P† R P) U) P†) U†`
    have hpR : ManyBody.IsSupportedOn (pᴴ * r * p) R.support := by
      have := isSupportedOn_toMatrix_mul_conjTranspose P⁻¹ (Pauli.isSupportedOn_toMatrix R)
      rwa [← Pauli.conjTranspose_toMatrix, Matrix.conjTranspose_conjTranspose] at this
    have h1 := hU.conj' _ _ hpR
    have h2 := isSupportedOn_toMatrix_mul_conjTranspose P h1
    have h3 := hU.conj _ _ h2
    have h : gcomm K r = U * (p * (Uᴴ * (pᴴ * r * p) * U) * pᴴ) * Uᴴ * rᴴ := by
      simp only [K, gcomm, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]
    rw [h]
    have hr := ((Pauli.isSupportedOn_toMatrix R).mono
      ((hU.subset _).trans (hU.subset _))).conjTranspose
    exact h3.mul hr

/-! ### The theorems -/

variable {𝓟 : Set (Op ι)}

/-- **Bravyi–König in one dimension.** Let `U` be a locality-preserving logical unitary. If
every logical Pauli operator `P ∈ 𝓟` agrees on the code with a Pauli operator `P'` whose
enlarged support `supp(P')⁺` is correctable, then `U` is at level `1` of the logical hierarchy:
it acts on the code as a logical Pauli operator up to phase. -/
theorem logicalLevel_one (hUl : IsLogical Q U) (hU : IsLocal U enl)
    (h𝓟 : ∀ P ∈ 𝓟, IsLogical Q P)
    (hclean : ∀ P ∈ 𝓟, ∃ P' : Pauli ι, Preserves Q (Pauli.toMatrix P') ∧
      EqOn Q P (Pauli.toMatrix P') ∧
      QCode.Detects Q (ManyBody.supportedOperators (fun _ : ι => F2) (enl P'.support))) :
    LogicalLevel Q 𝓟 1 U := by
  intro P hP
  obtain ⟨P', hP'p, hPP', hdet⟩ := hclean P hP
  have hP'l : IsLogical Q (Pauli.toMatrix P') := ⟨Pauli.toMatrix_mem_unitaryGroup _, hP'p⟩
  refine logicalLevel_zero_congr
    (eqOn_gcomm hUl hUl (h𝓟 P hP) hP'l (fun _ _ => rfl) hPP') ?_
  exact exists_smul_of_detectable (hdet (hU.isSupportedOn_gcomm P'))
    (hUl.gcomm hP'l).preserves

/-- **Bravyi–König in two dimensions.** Let `U` be a locality-preserving logical unitary. If
for every two logical Pauli operators `P, R ∈ 𝓟` there are Pauli operators `P'`, `R'` agreeing
with them on the code such that `supp(P')⁺ ∩ supp(R')⁺⁺` is correctable, then `U` is at level
`2` of the logical hierarchy: it acts on the code as a logical Clifford gate. -/
theorem logicalLevel_two (hUl : IsLogical Q U) (hU : IsLocal U enl)
    (h𝓟 : ∀ P ∈ 𝓟, IsLogical Q P)
    (hclean : ∀ P ∈ 𝓟, ∀ R ∈ 𝓟, ∃ P' R' : Pauli ι, Preserves Q (Pauli.toMatrix P') ∧
      Preserves Q (Pauli.toMatrix R') ∧ EqOn Q P (Pauli.toMatrix P') ∧
      EqOn Q R (Pauli.toMatrix R') ∧
      QCode.Detects Q (ManyBody.supportedOperators (fun _ : ι => F2)
        (enl P'.support ∩ enl (enl R'.support)))) :
    LogicalLevel Q 𝓟 2 U := by
  intro P hP R hR
  obtain ⟨P', R', hP'p, hR'p, hPP', hRR', hdet⟩ := hclean P hP R hR
  have hP'l : IsLogical Q (Pauli.toMatrix P') := ⟨Pauli.toMatrix_mem_unitaryGroup _, hP'p⟩
  have hR'l : IsLogical Q (Pauli.toMatrix R') := ⟨Pauli.toMatrix_mem_unitaryGroup _, hR'p⟩
  have hK := eqOn_gcomm hUl hUl (h𝓟 P hP) hP'l (fun _ _ => rfl) hPP'
  refine logicalLevel_zero_congr
    (eqOn_gcomm (hUl.gcomm (h𝓟 P hP)) (hUl.gcomm hP'l) (h𝓟 R hR) hR'l hK hRR') ?_
  exact exists_smul_of_detectable (hdet (hU.isSupportedOn_gcomm_gcomm P' R'))
    ((hUl.gcomm hP'l).gcomm hR'l).preserves

/-- **Bravyi–König in two dimensions, geometric form.** Suppose every logical Pauli operator
agrees on the code with a Pauli operator supported off the region `A`, and with one supported
off the region `B`, and the region `(Aᶜ)⁺ ∩ (Bᶜ)⁺⁺` is correctable. Then every
locality-preserving logical unitary acts on the code as a logical Clifford gate. -/
theorem logicalLevel_two_of_regions (hUl : IsLogical Q U) (hU : IsLocal U enl)
    (hmono : Monotone enl) (h𝓟 : ∀ P ∈ 𝓟, IsLogical Q P) (A B : Finset ι)
    (hA : ∀ P ∈ 𝓟, ∃ P' : Pauli ι, Preserves Q (Pauli.toMatrix P') ∧
      EqOn Q P (Pauli.toMatrix P') ∧ Disjoint P'.support A)
    (hB : ∀ P ∈ 𝓟, ∃ P' : Pauli ι, Preserves Q (Pauli.toMatrix P') ∧
      EqOn Q P (Pauli.toMatrix P') ∧ Disjoint P'.support B)
    (hdet : QCode.Detects Q (ManyBody.supportedOperators (fun _ : ι => F2)
      (enl (Finset.univ \ A) ∩ enl (enl (Finset.univ \ B))))) :
    LogicalLevel Q 𝓟 2 U := by
  refine logicalLevel_two hUl hU h𝓟 fun P hP R hR => ?_
  obtain ⟨P', hP'p, hPP', hPA⟩ := hA P hP
  obtain ⟨R', hR'p, hRR', hRB⟩ := hB R hR
  refine ⟨P', R', hP'p, hR'p, hPP', hRR', hdet.mono ?_⟩
  have h1 : P'.support ⊆ Finset.univ \ A := fun i hi =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, Finset.disjoint_left.mp hPA hi⟩
  have h2 : R'.support ⊆ Finset.univ \ B := fun i hi =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, Finset.disjoint_left.mp hRB hi⟩
  exact ManyBody.supportedOperators_mono (Finset.inter_subset_inter (hmono h1) (hmono (hmono h2)))

/-! ### Stabilizer codes -/

open StabCode Pauli in
/-- The logical Pauli operators of a stabilizer code: the matrices of the elements of its
normalizer. -/
noncomputable def logicalPaulis (S : StabCode ι) : Set (Op ι) :=
  toMatrix '' (S.normalizer : Set (Pauli ι))

section Stabilizer

open StabCode Pauli

variable {S : StabCode ι}

/-- The matrix of an element of the normalizer is a logical unitary. -/
theorem isLogical_toMatrix {N : Pauli ι} (hN : N ∈ S.normalizer) :
    IsLogical S.codeSpace (toMatrix N) :=
  ⟨toMatrix_mem_unitaryGroup N, fun _ hψ => toMatrix_mulVec_mem_codeSpace hN hψ⟩

theorem isLogical_of_mem_logicalPaulis : ∀ P ∈ logicalPaulis S, IsLogical S.codeSpace P := by
  rintro _ ⟨N, hN, rfl⟩
  exact isLogical_toMatrix hN

/-- For a stabilizer code, a region is correctable in the Hilbert-space sense (every operator
supported on it is detectable) exactly when it is correctable for erasures. -/
theorem detects_supportedOperators_iff {L : Finset ι} :
    QCode.Detects S.codeSpace (ManyBody.supportedOperators (fun _ : ι => F2) L) ↔ S.CorrectsErasure
        L := by
  rw [show (ManyBody.supportedOperators (fun _ : ι => F2) L : Set (Op ι)) =
      (Subalgebra.toSubmodule (ManyBody.supportedOperators (fun _ : ι => F2) L).toSubalgebra :
        Set (Op ι)) from rfl,
    ← GenPauli.span_toMatrix_support_subset (φ := F2.toPhase) Pauli.phaseChar
      Pauli.isPrimitive_phaseChar_toPhase L,
    QCode.detects_span_iff, detects_codeSpace_iff, correctsErasure_iff]
  exact ⟨fun h P hPN hP => h P hP hPN, fun h P hP hPN => h P hPN hP⟩

/-- **Cleaning on the code space** (Bravyi–Terhal): if the region `L` is correctable, every
logical Pauli operator acts on the code as a logical Pauli operator supported off `L`. -/
theorem exists_clean {L : Finset ι} (hL : S.CorrectsErasure L) {N : Pauli ι}
    (hN : N ∈ S.normalizer) :
    ∃ N' ∈ S.normalizer, EqOn S.codeSpace (toMatrix N) (toMatrix N') ∧ Disjoint N'.support L := by
  obtain ⟨M, hM, N', hN', rfl, hd⟩ := exists_logical_disjoint_of_correctsErasure hL hN
  refine ⟨N', hN', fun ψ hψ => ?_, hd⟩
  rw [map_mul, ← mulVec_mulVec, mem_codeSpace.1 (toMatrix_mulVec_mem_codeSpace hN' hψ) M hM]

/-- **Bravyi–König for stabilizer codes, one dimension.** If a region `A` is correctable and
so is the enlargement `(Aᶜ)⁺` of its complement, every locality-preserving logical unitary acts
on the code as a logical Pauli operator up to phase. -/
theorem logicalLevel_one_of_correctsErasure (hUl : IsLogical S.codeSpace U) (hU : IsLocal U enl)
    (hmono : Monotone enl) (A : Finset ι) (hA : S.CorrectsErasure A)
    (hA' : S.CorrectsErasure (enl (Finset.univ \ A))) :
    LogicalLevel S.codeSpace (logicalPaulis S) 1 U := by
  refine logicalLevel_one hUl hU isLogical_of_mem_logicalPaulis ?_
  rintro _ ⟨N, hN, rfl⟩
  obtain ⟨N', hN', heq, hd⟩ := exists_clean hA hN
  refine ⟨N', (isLogical_toMatrix hN').preserves, heq,
    (detects_supportedOperators_iff.2 hA').mono (ManyBody.supportedOperators_mono (hmono ?_))⟩
  exact fun i hi => Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, Finset.disjoint_left.mp hd hi⟩

/-- **Bravyi–König for stabilizer codes, two dimensions.** If the regions `A`, `B` and
`(Aᶜ)⁺ ∩ (Bᶜ)⁺⁺` are correctable, every locality-preserving logical unitary acts on the code as
a logical Clifford gate. -/
theorem logicalLevel_two_of_correctsErasure (hUl : IsLogical S.codeSpace U) (hU : IsLocal U enl)
    (hmono : Monotone enl) (A B : Finset ι) (hA : S.CorrectsErasure A)
    (hB : S.CorrectsErasure B)
    (hAB : S.CorrectsErasure (enl (Finset.univ \ A) ∩ enl (enl (Finset.univ \ B)))) :
    LogicalLevel S.codeSpace (logicalPaulis S) 2 U := by
  refine logicalLevel_two_of_regions hUl hU hmono isLogical_of_mem_logicalPaulis A B ?_ ?_
    (detects_supportedOperators_iff.2 hAB)
  · rintro _ ⟨N, hN, rfl⟩
    obtain ⟨N', hN', heq, hd⟩ := exists_clean hA hN
    exact ⟨N', (isLogical_toMatrix hN').preserves, heq, hd⟩
  · rintro _ ⟨N, hN, rfl⟩
    obtain ⟨N', hN', heq, hd⟩ := exists_clean hB hN
    exact ⟨N', (isLogical_toMatrix hN').preserves, heq, hd⟩

/-- **Bravyi–König by counting.** For a stabilizer code of distance at least `d`, if the regions
`A`, `B` and `(Aᶜ)⁺ ∩ (Bᶜ)⁺⁺` all have fewer than `d` qubits, every locality-preserving logical
unitary acts on the code as a logical Clifford gate. -/
theorem logicalLevel_two_of_distGE (hUl : IsLogical S.codeSpace U) (hU : IsLocal U enl)
    (hmono : Monotone enl) {d : ℕ} (hd : S.DistGE d) (A B : Finset ι) (hA : A.card < d)
    (hB : B.card < d)
    (hAB : (enl (Finset.univ \ A) ∩ enl (enl (Finset.univ \ B))).card < d) :
    LogicalLevel S.codeSpace (logicalPaulis S) 2 U :=
  logicalLevel_two_of_correctsErasure hUl hU hmono A B (correctsErasure_of_card_lt hd hA)
    (correctsErasure_of_card_lt hd hB) (correctsErasure_of_card_lt hd hAB)

end Stabilizer

end BravyiKoenig
