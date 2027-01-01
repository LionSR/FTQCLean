/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Transversal.Limits.BravyiKoenigCircuit
import FTQCLean.FT.Transversal.Limits.PastawskiYoshida

/-!
# The Bravyi–König theorem at every level of the hierarchy

The `D`-dimensional Bravyi–König theorem says that a locality-preserving logical unitary on a
`D`-dimensional local stabilizer code acts at level `D` of the Clifford hierarchy. Its proof
iterates the commutator: with `K₀ = U` and `K_{j+1} = [K_j, P_{j+1}]` for logical Pauli
operators `P_j`,

* each `K_j` is again locality preserving, with enlargement `enl^(2^j)` (`IsLocal.gcomm`);
* `K_{j+1}` is supported on `supp(K_j) ∩ enl^(2^j)(supp P_{j+1})`
  (`isSupportedOn_gcomm_of_isLocal`);
* if every logical Pauli operator can be cleaned off the region `A_j`, the support of `K_k` lies
  in `core enl [A₁, …, A_k] = (A₁ᶜ)⁺ ∩ (A₂ᶜ)⁺⁺ ∩ (A₃ᶜ)⁺⁴ ∩ ⋯`, and if that region is
  correctable then `K_k` acts on the code as a scalar.

This file proves the theorem in this abstract form, for any number of regions
(`BravyiKoenig.logicalLevel_of_regionList`), specialises it to stabilizer codes
(`BravyiKoenig.logicalLevel_of_correctsErasure_list`) and, through the radius bound
`core (ball ρ) As T ⊆ coreBall ρ As T` (enlargement radii `ρ, 2ρ, 4ρ, …`), to constant-depth
circuits of geometrically local gates (`BravyiKoenig.logicalLevel_of_circuit_list`).
For two regions it recovers `BravyiKoenig.logicalLevel_two_of_correctsErasure`.

Source: S. Bravyi and R. König, *Classification of topologically protected gates for local
stabilizer codes*, Phys. Rev. Lett. 110, 170503 (2013), arXiv:1206.1609.
-/

open Matrix

namespace BravyiKoenig

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : QCode (ι → F2)}

/-! ### Commutators of locality-preserving unitaries -/

/-- Conjugation of an operator supported on `S` by `P†` stays supported on `S`. -/
theorem isSupportedOn_conjTranspose_toMatrix_mul (P : Pauli ι) {A : QubitOp ι} {S : Finset ι}
    (hA : A.IsSupportedOn S) :
    ((Pauli.toMatrix P)ᴴ * A * Pauli.toMatrix P).IsSupportedOn S := by
  have := isSupportedOn_toMatrix_mul_conjTranspose P⁻¹ hA
  rwa [← Pauli.conjTranspose_toMatrix, Matrix.conjTranspose_conjTranspose] at this

/-- **The commutator of a locality-preserving unitary with a Pauli operator is locality
preserving**, with the enlargement applied twice. -/
theorem IsLocal.gcomm {U : QubitOp ι} {enl : Finset ι → Finset ι} (hU : IsLocal U enl)
    (P : Pauli ι) : IsLocal (BravyiKoenig.gcomm U (Pauli.toMatrix P)) fun S => enl (enl S) where
  subset S := (hU.subset S).trans (hU.subset _)
  conj S A hA := by
    set p := Pauli.toMatrix P
    have h : BravyiKoenig.gcomm U p * A * (BravyiKoenig.gcomm U p)ᴴ =
        U * (p * (Uᴴ * (pᴴ * A * p) * U) * pᴴ) * Uᴴ := by
      simp only [BravyiKoenig.gcomm, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]
    rw [h]
    exact hU.conj _ _ (isSupportedOn_toMatrix_mul_conjTranspose P
      (hU.conj' _ _ (isSupportedOn_conjTranspose_toMatrix_mul P hA)))
  conj' S A hA := by
    set p := Pauli.toMatrix P
    have h : (BravyiKoenig.gcomm U p)ᴴ * A * BravyiKoenig.gcomm U p =
        p * (U * (pᴴ * (Uᴴ * A * U) * p) * Uᴴ) * pᴴ := by
      simp only [BravyiKoenig.gcomm, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]
    rw [h]
    exact isSupportedOn_toMatrix_mul_conjTranspose P
      (hU.conj _ _ (isSupportedOn_conjTranspose_toMatrix_mul P (hU.conj' _ _ hA)))

/-- **Support of a commutator.** If `K` is supported on `T` and locality preserving with
enlargement `f`, then `[K, R]` is supported on `T ∩ f(supp R)`. -/
theorem isSupportedOn_gcomm_of_isLocal {K : QubitOp ι} {T : Finset ι} {f : Finset ι → Finset ι}
    (hK : K.IsSupportedOn T) (hKl : IsLocal K f) (R : Pauli ι) :
    (BravyiKoenig.gcomm K (Pauli.toMatrix R)).IsSupportedOn (T ∩ f R.support) := by
  set r := Pauli.toMatrix R
  refine Matrix.IsSupportedOn.inter ?_ ?_
  · have h : BravyiKoenig.gcomm K r = K * (r * Kᴴ * rᴴ) := by
      simp only [BravyiKoenig.gcomm, Matrix.mul_assoc]
    rw [h]
    exact hK.mul (isSupportedOn_toMatrix_mul_conjTranspose R hK.conjTranspose)
  · exact (hKl.conj _ _ (Pauli.isSupportedOn_toMatrix R)).mul
      ((Pauli.isSupportedOn_toMatrix R).mono (hKl.subset _)).conjTranspose

/-! ### The core region -/

/-- The core region `T ∩ f(A₁ᶜ) ∩ f²(A₂ᶜ) ∩ f⁴(A₃ᶜ) ∩ ⋯`, where `f²` is `f` applied twice. -/
def core : (Finset ι → Finset ι) → List (Finset ι) → Finset ι → Finset ι
  | _, [], T => T
  | f, A :: As, T => core (fun S => f (f S)) As (T ∩ f (Finset.univ \ A))

/-- Every logical operator in `𝓟` agrees on the code with a Pauli operator preserving the code
and supported off `A`. -/
def Cleanable (Q : QCode (ι → F2)) (𝓟 : Set (QubitOp ι)) (A : Finset ι) : Prop :=
  ∀ P ∈ 𝓟, ∃ P' : Pauli ι, Preserves Q (Pauli.toMatrix P') ∧ EqOn Q P (Pauli.toMatrix P') ∧
    Disjoint P'.support A

variable {𝓟 : Set (QubitOp ι)}

/-- **The iterated Bravyi–König argument.** -/
theorem logicalLevel_of_core (h𝓟 : ∀ P ∈ 𝓟, IsLogical Q P) :
    ∀ (As : List (Finset ι)) (f : Finset ι → Finset ι) (T : Finset ι) (K : QubitOp ι),
      Monotone f → IsLogical Q K → IsLocal K f → K.IsSupportedOn T →
      (∀ A ∈ As, Cleanable Q 𝓟 A) →
      QCode.Detects Q (supportedOperators (fun _ : ι => F2) (core f As T)) →
      LogicalLevel Q 𝓟 As.length K
  | [], _, _, _, _, hK, _, hT, _, hdet =>
    logicalLevel_zero.2 (exists_smul_of_detectable (hdet hT) hK.preserves)
  | A :: As, f, T, K, hf, hK, hKl, hT, hAs, hdet => by
    change LogicalLevel Q 𝓟 (As.length + 1) K
    rw [logicalLevel_succ]
    intro P hP
    obtain ⟨P', hP'p, hPP', hdisj⟩ := hAs A List.mem_cons_self P hP
    have hP'l : IsLogical Q (Pauli.toMatrix P') := ⟨Pauli.toMatrix_mem_unitaryGroup _, hP'p⟩
    refine logicalLevel_congr h𝓟 _ (hK.gcomm (h𝓟 P hP)) (hK.gcomm hP'l)
      (eqOn_gcomm hK hK (h𝓟 P hP) hP'l (fun _ _ => rfl) hPP') ?_
    have h1 : P'.support ⊆ Finset.univ \ A := fun i hi =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, Finset.disjoint_left.mp hdisj hi⟩
    exact logicalLevel_of_core h𝓟 As (fun S => f (f S)) (T ∩ f (Finset.univ \ A)) _
      (hf.comp hf) (hK.gcomm hP'l) (hKl.gcomm P')
      ((isSupportedOn_gcomm_of_isLocal hT hKl P').mono
        (Finset.inter_subset_inter subset_rfl (hf h1)))
      (fun A' hA' => hAs A' (List.mem_cons_of_mem A hA')) hdet

/-- **Bravyi–König at level `k`, geometric form.** Let `U` be a locality-preserving logical
unitary with monotone enlargement `enl`, and `A₁, …, A_k` regions off which every logical
operator can be cleaned. If the core region `(A₁ᶜ)⁺ ∩ (A₂ᶜ)⁺⁺ ∩ (A₃ᶜ)⁺⁴ ∩ ⋯` is correctable, then
`U` is at level `k` of the logical hierarchy. -/
theorem logicalLevel_of_regionList {U : QubitOp ι} {enl : Finset ι → Finset ι}
    (hUl : IsLogical Q U) (hU : IsLocal U enl) (hmono : Monotone enl)
    (h𝓟 : ∀ P ∈ 𝓟, IsLogical Q P) (As : List (Finset ι)) (hAs : ∀ A ∈ As, Cleanable Q 𝓟 A)
    (hdet : QCode.Detects Q (supportedOperators (fun _ : ι => F2) (core enl As Finset.univ))) :
    LogicalLevel Q 𝓟 As.length U :=
  logicalLevel_of_core h𝓟 As enl Finset.univ U hmono hUl hU (Matrix.isSupportedOn_univ U) hAs
    hdet

/-! ### Stabilizer codes -/

section Stabilizer

open StabCode Pauli

variable {S : StabCode ι}

theorem cleanable_of_correctsErasure {A : Finset ι} (hA : S.CorrectsErasure A) :
    Cleanable S.codeSpace (logicalPaulis S) A := by
  rintro _ ⟨N, hN, rfl⟩
  obtain ⟨N', hN', heq, hd⟩ := exists_clean hA hN
  exact ⟨N', (isLogical_toMatrix hN').preserves, heq, hd⟩

/-- **Bravyi–König for stabilizer codes at level `k`.** If the regions `A₁, …, A_k` and the core
region `(A₁ᶜ)⁺ ∩ (A₂ᶜ)⁺⁺ ∩ (A₃ᶜ)⁺⁴ ∩ ⋯` are correctable, every locality-preserving logical
unitary is at level `k` of the logical Clifford hierarchy. -/
theorem logicalLevel_of_correctsErasure_list {U : QubitOp ι} {enl : Finset ι → Finset ι}
    (hUl : IsLogical S.codeSpace U) (hU : IsLocal U enl) (hmono : Monotone enl)
    (As : List (Finset ι)) (hAs : ∀ A ∈ As, S.CorrectsErasure A)
    (hcore : S.CorrectsErasure (core enl As Finset.univ)) :
    LogicalLevel S.codeSpace (logicalPaulis S) As.length U :=
  logicalLevel_of_regionList hUl hU hmono isLogical_of_mem_logicalPaulis As
    (fun A hA => cleanable_of_correctsErasure (hAs A hA)) (detects_supportedOperators_iff.2 hcore)

end Stabilizer

/-! ### Distances -/

section Dist

variable {dist : ι → ι → ℕ}

/-- The core region for balls of radii `ρ, 2ρ, 4ρ, …`. -/
def coreBall (dist : ι → ι → ℕ) : ℕ → List (Finset ι) → Finset ι → Finset ι
  | _, [], T => T
  | ρ, A :: As, T => coreBall dist (2 * ρ) As (T ∩ ball dist ρ (Finset.univ \ A))

/-- **The radius bound.** If `f` enlarges by at most `ρ`, the core region of `f` lies in the
core region for balls of radii `ρ, 2ρ, 4ρ, …`. -/
theorem core_subset_coreBall (hd : IsDist dist) :
    ∀ (As : List (Finset ι)) (f : Finset ι → Finset ι) (ρ : ℕ) (T T' : Finset ι),
      (∀ S, f S ⊆ ball dist ρ S) → T ⊆ T' → core f As T ⊆ coreBall dist ρ As T'
  | [], _, _, _, _, _, hT => hT
  | A :: As, f, ρ, T, T', hf, hT => by
    refine core_subset_coreBall hd As (fun S => f (f S)) (2 * ρ) _ _ (fun S => ?_)
      (Finset.inter_subset_inter hT (hf _))
    refine ((hf _).trans (ball_monotone ρ (hf S))).trans ?_
    rw [two_mul]
    exact ball_ball hd ρ ρ S

/-- **Bravyi–König for constant-depth local circuits, level `k`.** Let `Ls` be a circuit of
layers of gates of diameter at most `r`, implementing a logical gate of the stabilizer code `S`.
If the regions `A₁, …, A_k` are correctable and so is
`ball_ρ(A₁ᶜ) ∩ ball_{2ρ}(A₂ᶜ) ∩ ball_{4ρ}(A₃ᶜ) ∩ ⋯` with `ρ = depth · r`, the gate is at level `k`
of the logical Clifford hierarchy. -/
theorem logicalLevel_of_circuit_list (hd : IsDist dist) {r : ℕ} {S : StabCode ι}
    {Ls : List (List (Gate ι))} (hLs : ∀ L ∈ Ls, IsLayer L ∧ HasDiam dist r L)
    (hUl : IsLogical S.codeSpace (circuitMat Ls)) (As : List (Finset ι))
    (hAs : ∀ A ∈ As, S.CorrectsErasure A)
    (hcore : S.CorrectsErasure (coreBall dist (Ls.length * r) As Finset.univ)) :
    LogicalLevel S.codeSpace (logicalPaulis S) As.length (circuitMat Ls) := by
  refine logicalLevel_of_correctsErasure_list hUl (isLocal_circuitMat hd hLs) (ball_monotone _)
    As hAs ?_
  rw [StabCode.correctsErasure_iff] at hcore ⊢
  exact fun P hP hPU => hcore P hP (hPU.trans
    (core_subset_coreBall hd As _ _ _ _ (fun _ => subset_rfl) subset_rfl))

end Dist

end BravyiKoenig
