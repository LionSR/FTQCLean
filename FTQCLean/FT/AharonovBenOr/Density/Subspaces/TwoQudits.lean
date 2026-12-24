/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Density.Polynomial.TangentDirections
import QICLean.Circuit.Gate.Givens

/-!
# One-qudit gates and permutations of the basis generate all unitaries

Let `P` be the basis of one qudit and `Q` the basis of any other register. The unitaries on `P` and
the permutations of the basis `P × Q` generate every unitary on `P × Q`, exactly and with no limit
(`local_permutations_top`). For two qudits this is Lemma 5 (`lemma5`).

A phase on one basis state of `P`, combined with its image under a permutation, is a two-level phase
on two words. Conjugation by one-qudit gates turns it into a two-level rotation, and permutations
move it to any two words. Two-level rotations and phases generate all unitaries of determinant one.

Source: Aharonov and Ben-Or, SIAM J. Comput. 38 (2008), Section 6, Lemma 5. The paper reduces the
statement to two qubits and Lemma 4.
-/

open scoped Kronecker
open Matrix Finset QuantumCircuit

namespace FTQCLean.AharonovBenOr.TwoQudits

noncomputable section

open PolynomialDensity

variable {N P Q : Type} [Fintype N] [DecidableEq N] [Fintype P] [DecidableEq P] [Fintype Q]
  [DecidableEq Q]

/-!
## Two-level matrices under a permutation
-/

section

theorem permute_twoLevel (e : Equiv.Perm N) (a b : N) (g : Matrix (Fin 2) (Fin 2) ℂ) :
    (permutation e : Matrix N N ℂ) * twoLevel a b g * (permutation e : Matrix N N ℂ)ᴴ =
      twoLevel (e a) (e b) g := by
  ext i j
  rw [permute_entry]
  have h (i c : N) : e.symm i = c ↔ i = e c := e.symm_apply_eq
  simp only [twoLevel, of_apply, twoLevelIdx, h, e.apply_symm_apply]

/-- The diagonalization of a rotation. -/
def frame : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.sqrt 2 : ℂ)⁻¹ • !![1, 1; -Complex.I, Complex.I]

theorem half : (Real.sqrt 2 : ℂ)⁻¹ * star (Real.sqrt 2 : ℂ)⁻¹ = 1 / 2 := by
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem frame_adjoint :
    frameᴴ = star (Real.sqrt 2 : ℂ)⁻¹ • !![1, Complex.I; 1, -Complex.I] := by
  rw [frame, conjTranspose_smul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem frame_unitary : frame ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, frame_adjoint, frame, smul_mul_smul_comm, half]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

theorem frame_rotation (z : ℂ) : frame * diagTwo z * frameᴴ = rotTwo z := by
  rw [frame_adjoint, frame, Matrix.smul_mul, smul_mul_smul_comm, half]
  ext i j
  fin_cases i <;> fin_cases j <;> refine Complex.ext ?_ ?_ <;>
    simp [diagTwo, rotTwo] <;> ring

end

/-!
## The generated group
-/

section

variable (Q) in
/-- The one-qudit gate `u` on the first factor. -/
def onFirst (u : unitaryGroup P ℂ) : unitaryGroup (P × Q) ℂ :=
  ⟨(u : Matrix P P ℂ) ⊗ₖ (1 : Matrix Q Q ℂ), kronecker_mem_unitary u.property (one_mem _)⟩

variable {K : Subgroup (unitaryGroup (P × Q) ℂ)}

theorem coe_onFirst (u : unitaryGroup P ℂ) :
    (onFirst Q u : Matrix (P × Q) (P × Q) ℂ) = (u : Matrix P P ℂ) ⊗ₖ (1 : Matrix Q Q ℂ) := rfl

theorem onFirst_phase (a : P) (z : ℂ) (hz : ‖z‖ = 1) :
    (onFirst Q (axis a z hz) : Matrix (P × Q) (P × Q) ℂ) =
      diagonal fun x => if x.1 = a then z else 1 := by
  change diagonal (mark a z) ⊗ₖ (1 : Matrix Q Q ℂ) = _
  rw [← diagonal_one, diagonal_kronecker_diagonal]
  congr 1
  funext x
  simp [mark]

theorem level_phase (hK : ∀ u, onFirst Q u ∈ K) (hp : AllPerm K) {a b : P} (h : a ≠ b) (q : Q)
    (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ g ∈ K, (g : Matrix (P × Q) (P × Q) ℂ) = twoLevel (a, q) (b, q) (diagTwo z) := by
  have hz' : ‖star z‖ = 1 := by rw [norm_star, hz]
  let e := Equiv.swap (a, q) (b, q)
  refine ⟨onFirst Q (axis a z hz) *
    (permutation e * onFirst Q (axis a (star z) hz') * (permutation e)⁻¹),
    K.mul_mem (hK _) (K.mul_mem (K.mul_mem (hp e) (hK _)) (K.inv_mem (hp e))), ?_⟩
  have hu : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  change _ * (_ * _ * (permutation e : Matrix (P × Q) (P × Q) ℂ)ᴴ) = _
  ext x y
  rw [onFirst_phase, onFirst_phase, diagonal_mul, permute_entry, diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    rw [ite_eq_left rfl]
    by_cases ha : x = (a, q)
    · subst ha
      simp [e, h.symm, twoLevel, twoLevelIdx, diagTwo]
    by_cases hb : x = (b, q)
    · subst hb
      simp [e, h.symm, twoLevel, twoLevelIdx, diagTwo]
    · rw [show e.symm x = x from Equiv.swap_apply_of_ne_of_ne ha hb]
      by_cases hc : x.1 = a <;> 
        simp only [hc, ha, hb, twoLevel, of_apply, hu, or_self, and_self, ite_true, ite_false,
          mul_one]
  · rw [ite_eq_right fun he => hxy (e.symm.injective he), mul_zero]
    simp only [twoLevel, of_apply, hxy, ite_false]
    split_ifs with hs
    · obtain ⟨rfl | rfl, rfl | rfl⟩ := hs
      · exact absurd rfl hxy
      · simp [twoLevelIdx, h.symm, diagTwo]
      · simp [twoLevelIdx, h.symm, diagTwo]
      · exact absurd rfl hxy
    · rfl

theorem onFirst_apply (u : unitaryGroup P ℂ) (w : P × Q → ℂ) (p : P) (q : Q) :
    ((onFirst Q u : Matrix (P × Q) (P × Q) ℂ) *ᵥ w) (p, q) =
      ((u : Matrix P P ℂ) *ᵥ fun p => w (p, q)) p := by
  rw [coe_onFirst, mulVec, dotProduct, Fintype.sum_prod_type, mulVec, dotProduct]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single q (fun j _ hj => by simp [hj.symm]) (fun h => absurd (mem_univ q) h)]
  simp

theorem level_first {a b : P} (h : a ≠ b) (q : Q) {v g g' : Matrix (Fin 2) (Fin 2) ℂ}
    (hg : g' * v = v * g) {u : unitaryGroup P ℂ} (hu : (u : Matrix P P ℂ) = twoLevel a b v) :
    (onFirst Q u : Matrix (P × Q) (P × Q) ℂ) * twoLevel (a, q) (b, q) g =
      twoLevel (a, q) (b, q) g' * (onFirst Q u : Matrix (P × Q) (P × Q) ℂ) := by
  have hq : (a, q) ≠ (b, q) := fun he => h (congrArg Prod.fst he)
  have e (i j : Fin 2) := congrFun (congrFun hg i) j
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at e
  rw [Matrix.ext_iff_mulVec]
  intro w
  funext ⟨p, r⟩
  rw [← mulVec_mulVec, ← mulVec_mulVec, onFirst_apply, twoLevel_mulVec_apply hq, onFirst_apply,
    onFirst_apply, onFirst_apply, hu, twoLevel_mulVec_apply h, twoLevel_mulVec_apply h,
    twoLevel_mulVec_apply h, twoLevel_mulVec_apply h, twoLevel_mulVec_apply hq,
    twoLevel_mulVec_apply hq, twoLevel_mulVec_apply hq]
  simp only [Prod.mk.injEq, h.symm, h, false_and, true_and, ite_true, ite_false]
  by_cases hr : r = q
  · subst hr
    simp only [and_true, ite_true]
    split_ifs
    · linear_combination -w (a, r) * e 0 0 - w (b, r) * e 0 1
    · linear_combination -w (a, r) * e 1 0 - w (b, r) * e 1 1
    · rfl
  · simp only [hr, and_false, ite_false]

theorem level_special (hK : ∀ u, onFirst Q u ∈ K) (hp : AllPerm K) {x y : P × Q} (h : x ≠ y)
    [Nontrivial P] {g : Matrix (Fin 2) (Fin 2) ℂ} (hg : IsSpecialTwo g) :
    ∃ k ∈ K, (k : Matrix (P × Q) (P × Q) ℂ) = twoLevel x y g := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne P
  have hq : (a, x.2) ≠ (b, x.2) := fun he => hab (congrArg Prod.fst he)
  suffices ∃ k ∈ K, (k : Matrix (P × Q) (P × Q) ℂ) = twoLevel (a, x.2) (b, x.2) g by
    obtain ⟨k, hk, hk'⟩ := this
    obtain ⟨e, he, he'⟩ := ordered_pair hq h
    refine ⟨permutation e * k * (permutation e)⁻¹,
      K.mul_mem (K.mul_mem (hp e) hk) (K.inv_mem (hp e)), ?_⟩
    change _ * (k : Matrix (P × Q) (P × Q) ℂ) * (permutation e : Matrix (P × Q) (P × Q) ℂ)ᴴ = _
    rw [hk', permute_twoLevel, he, he']
  obtain ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩ := hg
  · obtain ⟨k, hk, hk'⟩ := level_phase hK hp hab x.2 z hz
    let u : unitaryGroup P ℂ := ⟨twoLevel a b frame, twoLevel_mem_unitary hab frame_unitary⟩
    refine ⟨onFirst Q u * k * (onFirst Q u)⁻¹,
      K.mul_mem (K.mul_mem (hK u) hk) (K.inv_mem (hK u)), ?_⟩
    have hf : rotTwo z * frame = frame * diagTwo z := by
      rw [← frame_rotation, Matrix.mul_assoc, ← star_eq_conjTranspose,
        mem_unitaryGroup_iff'.mp frame_unitary, Matrix.mul_one]
    change (onFirst Q u : Matrix (P × Q) (P × Q) ℂ) * k *
      star (onFirst Q u : Matrix (P × Q) (P × Q) ℂ) = _
    rw [hk', level_first hab x.2 hf rfl, Matrix.mul_assoc,
      mem_unitaryGroup_iff.mp (onFirst Q u).property, Matrix.mul_one]
  · exact level_phase hK hp hab x.2 z hz

/-- The unitaries on one factor with at least two basis states and all permutations of the product
basis generate every unitary on the product. -/
theorem local_permutations_top [Nontrivial P] (hK : ∀ u, onFirst Q u ∈ K) (hp : AllPerm K) :
    K = ⊤ := by
  refine eq_top_iff.mpr fun U _ => ?_
  rcases isEmpty_or_nonempty Q with hQ | hQ
  · have : U = 1 := Subtype.ext (Subsingleton.elim _ _)
    exact this ▸ K.one_mem
  obtain ⟨a⟩ := (inferInstance : Nonempty P)
  -- correct the determinant by a phase on one factor
  have hd : ‖(U : Matrix (P × Q) (P × Q) ℂ).det‖ = 1 := by
    have := (mem_unitaryGroup_iff.mp U.property)
    have h₁ := congrArg Matrix.det this
    rw [det_mul, star_eq_conjTranspose, det_conjTranspose, det_one, Complex.star_def,
      Complex.mul_conj, Complex.normSq_eq_norm_sq] at h₁
    have h₂ : ‖(U : Matrix (P × Q) (P × Q) ℂ).det‖ ^ 2 = 1 := by exact_mod_cast h₁
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h₂
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (U : Matrix (P × Q) (P × Q) ℂ).det
    (Fintype.card_pos (α := Q))
  have hn : ‖z‖ = 1 := by
    have := congrArg norm hz
    rw [norm_pow, hd] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp this
  set k := onFirst Q (axis a z hn)
  have hk : (k : Matrix (P × Q) (P × Q) ℂ).det = (U : Matrix (P × Q) (P × Q) ℂ).det := by
    rw [onFirst_phase, det_diagonal, Fintype.prod_prod_type, ← hz]
    rw [prod_comm]
    simp
  suffices k⁻¹ * U ∈ K by
    have h₀ := K.mul_mem (hK (axis a z hn)) this
    rwa [mul_inv_cancel_left] at h₀
  have h₁ : ((k⁻¹ * U : unitaryGroup (P × Q) ℂ) : Matrix (P × Q) (P × Q) ℂ).det = 1 := by
    have h₂ : ((k⁻¹ * k : unitaryGroup (P × Q) ℂ) : Matrix (P × Q) (P × Q) ℂ).det = 1 := by
      rw [inv_mul_cancel, Submonoid.coe_one, det_one]
    rw [Submonoid.coe_mul, det_mul] at h₂ ⊢
    rwa [← hk]
  obtain ⟨l, -, hl, he⟩ := isTwoLevelWord_of_det_eq_one (k⁻¹ * U).property h₁
  have hw (l : List ((P × Q) × (P × Q) × Matrix (Fin 2) (Fin 2) ℂ))
      (hl : ∀ p ∈ l, p.1 ≠ p.2.1 ∧ IsSpecialTwo p.2.2) :
      ∃ g ∈ K, (g : Matrix (P × Q) (P × Q) ℂ) =
        (l.map fun p => twoLevel p.1 p.2.1 p.2.2).prod := by
    induction l with
    | nil => exact ⟨1, K.one_mem, rfl⟩
    | cons p l ih =>
      obtain ⟨g, hg, hg'⟩ := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
      obtain ⟨hp₁, hp₂⟩ := hl p List.mem_cons_self
      obtain ⟨h, hh, hh'⟩ := level_special hK hp hp₁ hp₂
      exact ⟨h * g, K.mul_mem hh hg, by
        rw [Submonoid.coe_mul, hh', hg', List.map_cons, List.prod_cons]⟩
  obtain ⟨g, hg, hg'⟩ := hw l hl
  rwa [Subtype.ext (he.trans hg'.symm)]

/-- Lemma 5 of Aharonov and Ben-Or. The unitaries on one of the two qudits and the permutations of
the basis of both qudits generate all unitaries on two qudits. No limit is needed. -/
theorem lemma5 : Subgroup.closure (Set.range (onFirst (P := P) P) ∪
    Set.range (permutation (N := P × P))) = ⊤ := by
  set K := Subgroup.closure (Set.range (onFirst (P := P) P) ∪
    Set.range (permutation (N := P × P)))
  have hK (u : unitaryGroup P ℂ) : onFirst P u ∈ K := Subgroup.subset_closure (.inl ⟨u, rfl⟩)
  have hp : AllPerm K := fun e => Subgroup.subset_closure (.inr ⟨e, rfl⟩)
  rcases subsingleton_or_nontrivial P with hP | hP
  · refine eq_top_iff.mpr fun U _ => ?_
    rcases isEmpty_or_nonempty P with h | ⟨⟨a⟩⟩
    · have : U = 1 := Subtype.ext (Subsingleton.elim _ _)
      exact this ▸ K.one_mem
    · let _ : Unique P := ⟨⟨a⟩, fun b => Subsingleton.elim b a⟩
      let e : P × P ≃ P := (Equiv.prodUnique P P)
      let u : unitaryGroup P ℂ := ⟨(U : Matrix (P × P) (P × P) ℂ).submatrix e.symm e.symm, by
        rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_submatrix,
          submatrix_mul_equiv, ← star_eq_conjTranspose, mem_unitaryGroup_iff.mp U.property,
          submatrix_one_equiv]⟩
      have : onFirst P u = U := Subtype.ext (by
        ext x y
        obtain rfl := Subsingleton.elim x y
        rw [coe_onFirst, kronecker_apply, one_apply_eq, mul_one]
        exact congrArg₂ (U : Matrix (P × P) (P × P) ℂ) (Subsingleton.elim _ _)
          (Subsingleton.elim _ _))
      exact this ▸ hK u
  · exact local_permutations_top hK hp

end

end

end FTQCLean.AharonovBenOr.TwoQudits
