/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.NoisyGates.BiEntanglingCNOT
import FTQCLean.Clifford.Matrix.Quotient

/-!
# Exact bi-entangling threshold for every two-qubit Clifford gate

`FTQCLean.Clifford.NoisyGates.BiEntanglingCNOT` proved that the noisy `CNOT` under independent
single-qubit depolarizing noise `(D_p ⊗ D_p) ∘ U` (Virmani, Huelga and Plenio,
arXiv:quant-ph/0408076, Section II and Section III (c), eq. (17)) is bi-entangling (eq. (2)) for
`p ≤ 1` if and only if `p ≥ (8 - 2√6)/5 ≈ 0.6202`.

This file generalizes that threshold to **every two-qubit Clifford gate `U : Clifford (Fin 2)`**
and establishes the complete exact dichotomy:

* **Local unitary and SWAP invariance** (`noisyChoiOf_local_mem_biEnt_iff`,
  `noisyChoiOf_swap_left_mem_biEnt_iff`): conjugating the output qubits or reference qubits by
  any single-qubit unitaries `L₀ ⊗ L₁`, `R₀ ⊗ R₁`, or left-multiplying `U` by `SWAP`, preserves
  membership of `noisyChoiOf U p` in `BiEnt`.
* **Four double cosets of `Sp(4, F₂)`** (`symplectic_fin2_decomp`) and **two-qubit Clifford
  decomposition** (`clifford_fin2_decomp`): every `U : Clifford (Fin 2)` factors as
  `(L₀ ⊗ L₁) * V * (R₀ ⊗ R₁)` for single-qubit unitaries `L₀, L₁, R₀, R₁` and
  `V ∈ {1, swap 0 1, cnot 0 1, swap 0 1 * cnot 0 1}`, with `V ∈ {1, swap 0 1}` if and only if
  `isNonEntanglingSymp (toSymplectic U)`.
* **Complete exact dichotomy** (`noisyChoiOf_mem_biEnt_of_nonEntangling`,
  `noisyChoiOf_mem_biEnt_iff_of_entangling`, `noisyChoiOf_clifford_dichotomy`):
  - Every non-entangling two-qubit Clifford gate (a local unitary `L₀ ⊗ L₁` or swapped local
    unitary `SWAP · (L₀ ⊗ L₁)`) has `noisyChoiOf U p ∈ BiEnt` for **all** `p ∈ [0, 1]`.
  - Every entangling two-qubit Clifford gate — including `CNOT`, reversed `CNOT`, `CZ`,
    `SWAP · CNOT`, and `iSWAP` (`noisyChoiOf_cz_mem_biEnt_iff`, `noisyChoiOf_iSWAP_mem_biEnt_iff`,
    `noisyChoiOf_swap_cnot_mem_biEnt_iff`, `noisyChoiOf_cnot10_mem_biEnt_iff`) — has the exact
    bi-entangling threshold `(8 - 2√6)/5` for all `p ≤ 1`.
-/

open Matrix
open scoped ComplexOrder

namespace Clifford

namespace BiEntanglingClifford

open BiEntanglingCNOT

/-! ### General noisy Choi state of a two-qubit gate -/

/-- The Choi vector `(1 ⊗ U) |+⟩_{A1B1} |+⟩_{A2B2}` of a two-qubit operator `U`. -/
noncomputable def choiVecOf (U : Matrix Q2 Q2 ℂ) (t : Q4) : ℂ := U (out t) (ref t) / 2

/-- The Jamiołkowski state of a two-qubit operator `U`. -/
noncomputable def choiOf (U : Matrix Q2 Q2 ℂ) : M4 :=
  vecMulVec (choiVecOf U) (star (choiVecOf U))

/-- The Jamiołkowski state of the noisy two-qubit gate `(D_p ⊗ D_p) ∘ U`
(Virmani–Huelga–Plenio, eq. (17)):
`(1 - p)² U + p(1 - p)(D ⊗ I)U + p(1 - p)(I ⊗ D)U + p² D ⊗ D`. -/
noncomputable def noisyChoiOf (U : Matrix Q2 Q2 ℂ) (p : ℝ) : M4 :=
  ((1 - p) ^ 2) • choiOf U +
    (p * (1 - p)) • (depol 2 (choiOf U) + depol 3 (choiOf U)) +
    (p ^ 2) • depol 2 (depol 3 (choiOf U))

theorem noisyChoiOf_cnot (p : ℝ) : noisyChoiOf (cnot (0 : Fin 2) 1) p = noisyChoi p := rfl

theorem choiOf_smul {c : ℂ} (hc : star c * c = 1) (U : Matrix Q2 Q2 ℂ) :
    choiOf (c • U) = choiOf U := by
  ext t s
  simp only [choiOf, vecMulVec_apply, Pi.star_apply, choiVecOf, Matrix.smul_apply, smul_eq_mul,
    mul_div_assoc, star_mul']
  calc c * (U (out t) (ref t) / 2) * (star c * star (U (out s) (ref s) / 2))
      = (star c * c) * (U (out t) (ref t) / 2 * star (U (out s) (ref s) / 2)) := by ring
    _ = U (out t) (ref t) / 2 * star (U (out s) (ref s) / 2) := by rw [hc, one_mul]

theorem noisyChoiOf_smul {c : ℂ} (hc : star c * c = 1) (U : Matrix Q2 Q2 ℂ) (p : ℝ) :
    noisyChoiOf (c • U) p = noisyChoiOf U p := by
  simp only [noisyChoiOf, choiOf_smul hc]

/-! ### Local unitary invariance of `depol`, `choiOf`, `noisyChoiOf`, and `BiEnt` -/

theorem unitary_transpose {α : Type*} [Fintype α] [DecidableEq α] {A : Matrix α α ℂ}
    (hA : A ∈ Matrix.unitaryGroup α ℂ) : Aᵀ ∈ Matrix.unitaryGroup α ℂ := by
  have h1 : A * Aᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hA
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  have hconj : (Aᵀ)ᴴ = (Aᴴ)ᵀ := rfl
  rw [hconj, ← Matrix.transpose_mul, h1, Matrix.transpose_one]

theorem piKron_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : ι → Matrix F2 F2 ℂ} (hK : ∀ i, K i ∈ Matrix.unitaryGroup F2 ℂ) :
    Matrix.piKron K ∈ Matrix.unitaryGroup (ι → F2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.piKron_conjTranspose,
    Matrix.piKron_mul]
  have h1 : (fun i => (K i)ᴴ * K i) = fun _ => (1 : Matrix F2 F2 ℂ) := by
    funext i; exact (Matrix.mem_unitaryGroup_iff').mp (hK i)
  rw [h1, Matrix.piKron_one]

theorem onSite_conj_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι)
    (A : Matrix F2 F2 ℂ) (M : Matrix (ι → F2) (ι → F2) ℂ) (t s : ι → F2) :
    (Qubit.onSite j A * M * (Qubit.onSite j A)ᴴ) t s =
      ∑ u : F2, ∑ v : F2,
        A (t j) u * M (Function.update t j u) (Function.update s j v) * star (A (s j) v) := by
  rw [Qubit.onSite_conjTranspose, Matrix.mul_apply]
  have hsum_s : ∀ f : (ι → F2) → ℂ,
      ∑ y : ι → F2, f y * Qubit.onSite j Aᴴ y s =
        ∑ v : F2, f (Function.update s j v) * star (A (s j) v) := by
    intro f
    have hinj : Function.Injective (Function.update s j) := fun u v h => by
      simpa using congrFun h j
    have hsub : ∑ y : ι → F2, f y * Qubit.onSite j Aᴴ y s =
        ∑ y ∈ Finset.univ.image (Function.update s j), f y * Qubit.onSite j Aᴴ y s := by
      refine Eq.symm (Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_)
      have hne : ¬ ∀ i ≠ j, y i = s i := by
        intro hall
        apply hy
        refine Finset.mem_image.2 ⟨y j, Finset.mem_univ _, ?_⟩
        funext i
        by_cases hi : i = j
        · subst hi; simp
        · simp [hi, hall i hi]
      simp [Qubit.onSite_apply, hne]
    rw [hsub, Finset.sum_image (fun _ _ _ _ h => hinj h)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Qubit.onSite_apply, ite_eq_left (fun i hi => by simp [hi]),
      Function.update_self, conjTranspose_apply]
  rw [hsum_s]
  have hsum_t : ∀ y : ι → F2,
      (Qubit.onSite j A * M) t y = ∑ u : F2, A (t j) u * M (Function.update t j u) y := by
    intro y
    rw [Matrix.mul_apply]
    have hinj : Function.Injective (Function.update t j) := fun u v h => by
      simpa using congrFun h j
    have hsub : ∑ x : ι → F2, Qubit.onSite j A t x * M x y =
        ∑ x ∈ Finset.univ.image (Function.update t j), Qubit.onSite j A t x * M x y := by
      refine Eq.symm (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_)
      have hne : ¬ ∀ i ≠ j, t i = x i := by
        intro hall
        apply hx
        refine Finset.mem_image.2 ⟨x j, Finset.mem_univ _, ?_⟩
        funext i
        by_cases hi : i = j
        · subst hi; simp
        · simp [hi, hall i hi]
      simp [Qubit.onSite_apply, hne]
    rw [hsub, Finset.sum_image (fun _ _ _ _ h => hinj h)]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Qubit.onSite_apply, ite_eq_left (fun i hi => by simp [hi]), Function.update_self]
  simp only [hsum_t, Finset.sum_mul]
  exact Finset.sum_comm

theorem depol_conj_onSite_eq (j : Fin 4) {A : Matrix F2 F2 ℂ}
    (hA : A ∈ Matrix.unitaryGroup F2 ℂ) (M : M4) :
    depol j (Qubit.onSite j A * M * (Qubit.onSite j A)ᴴ) =
      Qubit.onSite j A * depol j M * (Qubit.onSite j A)ᴴ := by
  have hAA' : A * Aᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hA
  have hA'A : Aᴴ * A = 1 := (Matrix.mem_unitaryGroup_iff').mp hA
  have h1 : depol j (Qubit.onSite j A * M * (Qubit.onSite j A)ᴴ) = depol j M := by
    ext t s
    simp only [depol, Matrix.of_apply]
    split_ifs with hts
    · refine congrArg ((1 / 2 : ℂ) * ·) ?_
      have hterm : ∀ x : F2,
          (Qubit.onSite j A * M * (Qubit.onSite j A)ᴴ) (Function.update t j x)
              (Function.update s j x) =
            ∑ u : F2, ∑ v : F2,
              A x u * M (Function.update t j u) (Function.update s j v) * star (A x v) := by
        intro x
        rw [onSite_conj_apply]
        simp only [Function.update_self, Function.update_idem]
      rw [Finset.sum_congr rfl fun x _ => hterm x]
      have hswap : ∑ x : F2, ∑ u : F2, ∑ v : F2,
            A x u * M (Function.update t j u) (Function.update s j v) * star (A x v) =
          ∑ u : F2, ∑ v : F2,
            (∑ x : F2, star (A x v) * A x u) *
              M (Function.update t j u) (Function.update s j v) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [hswap]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_eq_single u]
      · have huu := congrFun (congrFun hA'A u) u
        simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_eq] at huu
        rw [huu, one_mul]
      · intro v _ hvu
        have hvu' := congrFun (congrFun hA'A v) u
        simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_ne hvu] at hvu'
        rw [hvu', zero_mul]
      · simp
    · rfl
  have h2 : Qubit.onSite j A * depol j M * (Qubit.onSite j A)ᴴ = depol j M := by
    ext t s
    rw [onSite_conj_apply]
    have hdep : ∀ u v : F2,
        depol j M (Function.update t j u) (Function.update s j v) =
          if u = v then (1 / 2 : ℂ) * ∑ x : F2,
            M (Function.update t j x) (Function.update s j x) else 0 := fun u v => by
      simp only [depol, Matrix.of_apply, Function.update_self, Function.update_idem]
    have hdiag : ∀ u : F2, ∑ v : F2,
        A (t j) u * depol j M (Function.update t j u) (Function.update s j v) *
          star (A (s j) v) =
        (A (t j) u * star (A (s j) u)) * ((1 / 2 : ℂ) * ∑ x : F2,
          M (Function.update t j x) (Function.update s j x)) := fun u => by
      rw [Finset.sum_eq_single u
        (fun v _ hvu => by rw [hdep, ite_eq_right (Ne.symm hvu), mul_zero, zero_mul]) (by simp)]
      rw [hdep, ite_eq_left rfl]; ring
    rw [Finset.sum_congr rfl fun u _ => hdiag u, ← Finset.sum_mul]
    have hts := congrFun (congrFun hAA' (t j)) (s j)
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at hts
    rw [hts]
    simp only [depol, Matrix.of_apply]
    split_ifs <;> simp
  rw [h1, h2]

theorem depol_conj_onSite_ne {i j : Fin 4} (hij : i ≠ j) (A : Matrix F2 F2 ℂ) (M : M4) :
    depol j (Qubit.onSite i A * M * (Qubit.onSite i A)ᴴ) =
      Qubit.onSite i A * depol j M * (Qubit.onSite i A)ᴴ := by
  ext t s
  rw [onSite_conj_apply]
  simp only [depol, Matrix.of_apply, Function.update_of_ne hij.symm]
  split_ifs with hts
  · simp only [onSite_conj_apply, Function.update_of_ne hij]
    have hupd : ∀ (r : Q4) (x u : F2),
        Function.update (Function.update r j x) i u =
          Function.update (Function.update r i u) j x := fun r x u =>
      Function.update_comm hij.symm x u r
    simp only [hupd, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    refine Finset.sum_congr rfl fun x _ => by ring
  · simp

theorem depol_conj_piKron (j : Fin 4) {K : Fin 4 → Matrix F2 F2 ℂ}
    (hK : ∀ i, K i ∈ Matrix.unitaryGroup F2 ℂ) (M : M4) :
    depol j (Matrix.piKron K * M * (Matrix.piKron K)ᴴ) =
      Matrix.piKron K * depol j M * (Matrix.piKron K)ᴴ := by
  have hstep : ∀ i : Fin 4, ∀ N : M4,
      depol j (Qubit.onSite i (K i) * N * (Qubit.onSite i (K i))ᴴ) =
        Qubit.onSite i (K i) * depol j N * (Qubit.onSite i (K i))ᴴ := fun i N => by
    by_cases hij : i = j
    · subst hij; exact depol_conj_onSite_eq i (hK i) N
    · exact depol_conj_onSite_ne hij (K i) N
  have hconj : ∀ (A B N : M4), (A * B) * N * (A * B)ᴴ = A * (B * N * Bᴴ) * Aᴴ := fun A B N => by
    rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  have hdecomp : Matrix.piKron K =
      Qubit.onSite 0 (K 0) * (Qubit.onSite 1 (K 1) *
        (Qubit.onSite 2 (K 2) * Qubit.onSite 3 (K 3))) := by
    rw [Qubit.onSite, Qubit.onSite, Qubit.onSite, Qubit.onSite,
      Matrix.piKron_mul, Matrix.piKron_mul, Matrix.piKron_mul]
    congr 1; funext i; fin_cases i <;> simp
  rw [hdecomp, hconj, hconj, hconj, hstep 0, hstep 1, hstep 2, hstep 3, ← hconj, ← hconj, ← hconj]
  simp only [Matrix.mul_assoc]

theorem choiVecOf_local (L₀ L₁ R₀ R₁ : Matrix F2 F2 ℂ) (U : Matrix Q2 Q2 ℂ) :
    choiVecOf (Matrix.piKron ![L₀, L₁] * U * Matrix.piKron ![R₀, R₁]) =
      Matrix.piKron ![R₀ᵀ, R₁ᵀ, L₀, L₁] *ᵥ choiVecOf U := by
  funext t
  symm
  simp only [choiVecOf, mulVec, dotProduct, Matrix.piKron_apply, Matrix.mul_apply,
    Fin.prod_univ_four, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Matrix.transpose_apply]
  let e : Q4 ≃ Q2 × Q2 :=
    { toFun := fun s => (ref s, out s)
      invFun := fun ab => ![ab.1 0, ab.1 1, ab.2 0, ab.2 1]
      left_inv := fun s => by funext i; fin_cases i <;> rfl
      right_inv := fun ab => by
        ext i <;> fin_cases i <;> rfl }
  refine (Fintype.sum_equiv e _ (fun ab =>
      (R₀ (ab.1 0) (t 0) * R₁ (ab.1 1) (t 1) * L₀ (t 2) (ab.2 0) * L₁ (t 3) (ab.2 1)) *
        (U ab.2 ab.1 / 2)) (fun s => rfl)).trans ?_
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  change _ = (L₀ (t 2) (b 0) * L₁ (t 3) (b 1) * U b a * (R₀ (a 0) (t 0) * R₁ (a 1) (t 1))) / 2
  ring

theorem choiOf_local (L₀ L₁ R₀ R₁ : Matrix F2 F2 ℂ) (U : Matrix Q2 Q2 ℂ) :
    choiOf (Matrix.piKron ![L₀, L₁] * U * Matrix.piKron ![R₀, R₁]) =
      Matrix.piKron ![R₀ᵀ, R₁ᵀ, L₀, L₁] * choiOf U * (Matrix.piKron ![R₀ᵀ, R₁ᵀ, L₀, L₁])ᴴ := by
  rw [choiOf, choiOf, choiVecOf_local, star_mulVec, ← mul_vecMulVec, ← vecMulVec_mul,
    Matrix.mul_assoc]

theorem noisyChoiOf_local {L₀ L₁ R₀ R₁ : Matrix F2 F2 ℂ}
    (hL₀ : L₀ ∈ Matrix.unitaryGroup F2 ℂ) (hL₁ : L₁ ∈ Matrix.unitaryGroup F2 ℂ)
    (hR₀ : R₀ ∈ Matrix.unitaryGroup F2 ℂ) (hR₁ : R₁ ∈ Matrix.unitaryGroup F2 ℂ)
    (U : Matrix Q2 Q2 ℂ) (p : ℝ) :
    noisyChoiOf (Matrix.piKron ![L₀, L₁] * U * Matrix.piKron ![R₀, R₁]) p =
      Matrix.piKron ![R₀ᵀ, R₁ᵀ, L₀, L₁] * noisyChoiOf U p *
        (Matrix.piKron ![R₀ᵀ, R₁ᵀ, L₀, L₁])ᴴ := by
  have hK : ∀ i : Fin 4, (![R₀ᵀ, R₁ᵀ, L₀, L₁] : Fin 4 → Matrix F2 F2 ℂ) i ∈
      Matrix.unitaryGroup F2 ℂ := fun i => by
    fin_cases i
    · exact unitary_transpose hR₀
    · exact unitary_transpose hR₁
    · exact hL₀
    · exact hL₁
  simp only [noisyChoiOf, choiOf_local, depol_conj_piKron _ hK,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- Local unitary conjugation preserves `IsDensity`. -/
theorem isDensity_conj {A : Matrix Q2 Q2 ℂ} (hA : A ∈ Matrix.unitaryGroup Q2 ℂ)
    {α : Matrix Q2 Q2 ℂ} (hα : IsDensity α) : IsDensity (A * α * Aᴴ) := by
  refine ⟨hα.1.mul_mul_conjTranspose_same A, ?_⟩
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.star_eq_conjTranspose,
    (Matrix.mem_unitaryGroup_iff').mp hA, Matrix.one_mul, hα.2]

theorem piKron_conj_prodCut (K : Fin 4 → Matrix F2 F2 ℂ) (c : Fin 3) (α β : Matrix Q2 Q2 ℂ) :
    Matrix.piKron K * prodCut c α β * (Matrix.piKron K)ᴴ =
      prodCut c
        (Matrix.piKron ![K (cutX c 0), K (cutX c 1)] * α *
          (Matrix.piKron ![K (cutX c 0), K (cutX c 1)])ᴴ)
        (Matrix.piKron ![K (cutY c 0), K (cutY c 1)] * β *
          (Matrix.piKron ![K (cutY c 0), K (cutY c 1)])ᴴ) := by
  let e : Q4 ≃ Q2 × Q2 :=
    { toFun := fun s => (side (cutX c) s, side (cutY c) s)
      invFun := fun ab => fun k =>
        if k = cutX c 0 then ab.1 0
        else if k = cutX c 1 then ab.1 1
        else if k = cutY c 0 then ab.2 0
        else ab.2 1
      left_inv := fun s => by funext k; fin_cases c <;> fin_cases k <;> rfl
      right_inv := fun ab => by
        ext i <;> fin_cases c <;> fin_cases i <;> rfl }
  have hpi : ∀ r s : Q4,
      Matrix.piKron K r s =
        Matrix.piKron ![K (cutX c 0), K (cutX c 1)] (side (cutX c) r) (side (cutX c) s) *
          Matrix.piKron ![K (cutY c 0), K (cutY c 1)] (side (cutY c) r) (side (cutY c) s) := by
    intro r s
    simp only [Matrix.piKron_apply, Fin.prod_univ_four, Fin.prod_univ_two, side]
    fin_cases c <;> simp [cutX, cutY] <;> ring
  ext t s
  simp only [Matrix.mul_apply, Matrix.piKron_conjTranspose, prodCut, Matrix.of_apply]
  rw [Fintype.sum_equiv e _ (fun y =>
      (∑ x : Q4, Matrix.piKron K t x *
          (α (side (cutX c) x) y.1 * β (side (cutY c) x) y.2)) *
        (Matrix.piKron (fun i => (K i)ᴴ) (e.symm y) s))
      (fun y => by rw [e.symm_apply_apply]; rfl)]
  have hinner : ∀ y : Q2 × Q2,
      ∑ x : Q4, Matrix.piKron K t x * (α (side (cutX c) x) y.1 * β (side (cutY c) x) y.2) =
        (∑ a : Q2, Matrix.piKron ![K (cutX c 0), K (cutX c 1)] (side (cutX c) t) a * α a y.1) *
          (∑ b : Q2,
            Matrix.piKron ![K (cutY c 0), K (cutY c 1)] (side (cutY c) t) b * β b y.2) := by
    intro y
    rw [Fintype.sum_equiv e _ (fun x =>
        (Matrix.piKron ![K (cutX c 0), K (cutX c 1)] (side (cutX c) t) x.1 * α x.1 y.1) *
          (Matrix.piKron ![K (cutY c 0), K (cutY c 1)] (side (cutY c) t) x.2 * β x.2 y.2))
        (fun x => by rw [hpi t x]; simp only [e, Equiv.coe_fn_mk]; ring)]
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  have hpi' : ∀ y : Q2 × Q2,
      Matrix.piKron (fun i => (K i)ᴴ) (e.symm y) s =
        Matrix.piKron ![((K (cutX c 0))ᴴ), ((K (cutX c 1))ᴴ)] y.1 (side (cutX c) s) *
          Matrix.piKron ![((K (cutY c 0))ᴴ), ((K (cutY c 1))ᴴ)] y.2 (side (cutY c) s) := by
    intro y
    simp only [Matrix.piKron_apply, Fin.prod_univ_four, Fin.prod_univ_two, side,
      Matrix.cons_val_zero, Matrix.cons_val_one, conjTranspose_apply]
    fin_cases c <;> simp [e, cutX, cutY] <;> ring
  simp only [hinner, hpi', Fintype.sum_prod_type]
  have hfac : ∀ (f₁ g₁ f₂ g₂ : Q2 → ℂ),
      ∑ a : Q2, ∑ b : Q2, (f₁ a * f₂ b) * (g₁ a * g₂ b) =
        (∑ a : Q2, f₁ a * g₁ a) * (∑ b : Q2, f₂ b * g₂ b) := by
    intro f₁ g₁ f₂ g₂
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [hfac]
  have hconj2 : ∀ A B : Matrix F2 F2 ℂ, (fun i : Fin 2 => (![A, B] i)ᴴ) = ![Aᴴ, Bᴴ] := fun A B => by
    funext i; fin_cases i <;> rfl
  rw [hconj2, hconj2]

theorem conj_piKron_mem_biEnt {K : Fin 4 → Matrix F2 F2 ℂ}
    (hK : ∀ i, K i ∈ Matrix.unitaryGroup F2 ℂ) {M : M4} (hM : M ∈ BiEnt) :
    Matrix.piKron K * M * (Matrix.piKron K)ᴴ ∈ BiEnt := by
  let f : M4 →ₗ[ℝ] M4 :=
    { toFun := fun X => Matrix.piKron K * X * (Matrix.piKron K)ᴴ
      map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X => by simp }
  have himg : f '' products ⊆ products := by
    rintro _ ⟨_, ⟨c, α, β, hα, hβ, rfl⟩, rfl⟩
    refine ⟨c, _, _, ?_, ?_, piKron_conj_prodCut K c α β⟩
    · exact isDensity_conj (piKron_mem_unitaryGroup fun i => by fin_cases i <;> exact hK _) hα
    · exact isDensity_conj (piKron_mem_unitaryGroup fun i => by fin_cases i <;> exact hK _) hβ
  have hmem : f M ∈ f '' BiEnt := ⟨M, hM, rfl⟩
  rw [BiEnt, LinearMap.image_convexHull] at hmem
  exact convexHull_mono himg hmem

theorem conj_piKron_mem_biEnt_iff {K : Fin 4 → Matrix F2 F2 ℂ}
    (hK : ∀ i, K i ∈ Matrix.unitaryGroup F2 ℂ) (M : M4) :
    Matrix.piKron K * M * (Matrix.piKron K)ᴴ ∈ BiEnt ↔ M ∈ BiEnt := by
  refine ⟨fun h => ?_, conj_piKron_mem_biEnt hK⟩
  have hK' : ∀ i, (K i)ᴴ ∈ Matrix.unitaryGroup F2 ℂ := fun i => by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose]
    exact (Matrix.mem_unitaryGroup_iff).mp (hK i)
  have hback := conj_piKron_mem_biEnt hK' h
  have hU : (Matrix.piKron K)ᴴ * Matrix.piKron K = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp (piKron_mem_unitaryGroup hK)
  rw [← Matrix.piKron_conjTranspose, conjTranspose_conjTranspose] at hback
  have heq : (Matrix.piKron K)ᴴ * (Matrix.piKron K * M * (Matrix.piKron K)ᴴ) * Matrix.piKron K =
      M := by
    simp only [← Matrix.mul_assoc, hU, Matrix.one_mul]
    rw [Matrix.mul_assoc M, hU, Matrix.mul_one]
  rwa [heq] at hback

/-- **Local unitary invariance of the bi-entangling property for noisy two-qubit gates.** -/
theorem noisyChoiOf_local_mem_biEnt_iff {L₀ L₁ R₀ R₁ : Matrix F2 F2 ℂ}
    (hL₀ : L₀ ∈ Matrix.unitaryGroup F2 ℂ) (hL₁ : L₁ ∈ Matrix.unitaryGroup F2 ℂ)
    (hR₀ : R₀ ∈ Matrix.unitaryGroup F2 ℂ) (hR₁ : R₁ ∈ Matrix.unitaryGroup F2 ℂ)
    (U : Matrix Q2 Q2 ℂ) (p : ℝ) :
    noisyChoiOf (Matrix.piKron ![L₀, L₁] * U * Matrix.piKron ![R₀, R₁]) p ∈ BiEnt ↔
      noisyChoiOf U p ∈ BiEnt := by
  rw [noisyChoiOf_local hL₀ hL₁ hR₀ hR₁]
  refine conj_piKron_mem_biEnt_iff (fun i => ?_) _
  fin_cases i
  · exact unitary_transpose hR₀
  · exact unitary_transpose hR₁
  · exact hL₀
  · exact hL₁

/-! ### Wire-swap `B1 ↔ B2` invariance -/

/-- The output wire swap `SWAP_{B1, B2}` on four qubits. -/
def swap23 : M4 := swap (2 : Fin 4) 3

theorem swap23_mul_self : swap23 * swap23 = 1 :=
  permMat_mul_self_of_involutive (fun s => by funext i; simp [Equiv.swap_apply_self])

theorem conjTranspose_swap23 : swap23ᴴ = swap23 :=
  permMat_conjTranspose_of_involutive (fun s => by funext i; simp [Equiv.swap_apply_self])

theorem swap23_conj_apply (M : M4) (t s : Q4) :
    (swap23 * M * swap23ᴴ) t s = M (t ∘ Equiv.swap (2 : Fin 4) 3) (s ∘ Equiv.swap 2 3) := by
  rw [conjTranspose_swap23, swap23, swap]
  have h1 : ∀ a b : Q4,
      ((Matrix.of fun s' s => if s' = s ∘ Equiv.swap (2 : Fin 4) 3 then (1 : ℂ) else 0 : M4) *
          M) a b = M (a ∘ Equiv.swap 2 3) b := fun a b => by
    rw [Matrix.mul_apply, Finset.sum_eq_single (a ∘ Equiv.swap 2 3)]
    · have : a = (a ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap 2 3 := by
        funext i; simp
      rw [Matrix.of_apply, ite_eq_left this, one_mul]
    · intro x _ hx
      have : a ≠ x ∘ Equiv.swap (2 : Fin 4) 3 := fun h => hx (by rw [h]; funext i; simp)
      rw [Matrix.of_apply, ite_eq_right this, zero_mul]
    · simp
  rw [Matrix.mul_apply, Finset.sum_eq_single (s ∘ Equiv.swap 2 3)]
  · rw [h1, Matrix.of_apply, ite_eq_left rfl, mul_one]
  · intro x _ hx
    rw [Matrix.of_apply, ite_eq_right hx, mul_zero]
  · simp

theorem swap23_conj_depol_2 (M : M4) :
    depol 2 (swap23 * M * swap23ᴴ) = swap23 * depol 3 M * swap23ᴴ := by
  ext t s
  simp only [depol, Matrix.of_apply, swap23_conj_apply, Function.comp_apply,
    Equiv.swap_apply_right]
  split_ifs with h
  · congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1 <;> (funext i; fin_cases i <;> simp [Equiv.swap_apply_def])
  · rfl

theorem swap23_conj_depol_3 (M : M4) :
    depol 3 (swap23 * M * swap23ᴴ) = swap23 * depol 2 M * swap23ᴴ := by
  ext t s
  simp only [depol, Matrix.of_apply, swap23_conj_apply, Function.comp_apply,
    Equiv.swap_apply_left]
  split_ifs with h
  · congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1 <;> (funext i; fin_cases i <;> simp [Equiv.swap_apply_def])
  · rfl

theorem depol_comm_23 (M : M4) : depol 2 (depol 3 M) = depol 3 (depol 2 M) := by
  ext t s
  simp only [depol, Matrix.of_apply, Function.update_of_ne (by decide : (3 : Fin 4) ≠ 2),
    Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3)]
  by_cases h2 : t 2 = s 2 <;> by_cases h3 : t 3 = s 3 <;> simp only [h2, h3, ↓reduceIte]
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [Function.update_comm (by decide : (2 : Fin 4) ≠ 3),
      Function.update_comm (by decide : (2 : Fin 4) ≠ 3)]
  · simp
  · simp

theorem choiOf_swap_left (U : Matrix Q2 Q2 ℂ) :
    choiOf (swap (0 : Fin 2) 1 * U) = swap23 * choiOf U * swap23ᴴ := by
  have hvec : choiVecOf (swap (0 : Fin 2) 1 * U) = fun t => choiVecOf U (t ∘ Equiv.swap 2 3) := by
    funext t
    simp only [choiVecOf, swap, Matrix.mul_apply]
    rw [Finset.sum_eq_single (out t ∘ Equiv.swap 0 1)]
    · have h1 : out t = (out t ∘ Equiv.swap 0 1) ∘ Equiv.swap 0 1 := by funext i; simp
      have h2 : out t ∘ Equiv.swap (0 : Fin 2) 1 = out (t ∘ Equiv.swap 2 3) := by
        funext i; fin_cases i <;> rfl
      have h3 : ref t = ref (t ∘ Equiv.swap 2 3) := by
        funext i; fin_cases i <;> rfl
      rw [Matrix.of_apply, ite_eq_left h1, one_mul, h2, h3]
    · intro x _ hx
      have : out t ≠ x ∘ Equiv.swap 0 1 := fun h => hx (by rw [h]; funext i; simp)
      rw [Matrix.of_apply, ite_eq_right this, zero_mul]
    · simp
  ext t s
  rw [swap23_conj_apply, choiOf, choiOf, vecMulVec_apply, vecMulVec_apply, Pi.star_apply,
    Pi.star_apply, hvec]

theorem noisyChoiOf_swap_left (U : Matrix Q2 Q2 ℂ) (p : ℝ) :
    noisyChoiOf (swap (0 : Fin 2) 1 * U) p = swap23 * noisyChoiOf U p * swap23ᴴ := by
  simp only [noisyChoiOf, choiOf_swap_left, swap23_conj_depol_2, swap23_conj_depol_3,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [depol_comm_23, add_comm (swap23 * depol 3 (choiOf U) * swap23ᴴ)]

theorem conj_swap23_mem_biEnt {M : M4} (hM : M ∈ BiEnt) :
    swap23 * M * swap23ᴴ ∈ BiEnt := by
  let f : M4 →ₗ[ℝ] M4 :=
    { toFun := fun X => swap23 * X * swap23ᴴ
      map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X => by simp }
  have himg : f '' products ⊆ products := by
    rintro _ ⟨_, ⟨c, α, β, hα, hβ, rfl⟩, rfl⟩
    fin_cases c
    · refine ⟨1, α, β, hα, hβ, ?_⟩
      change swap23 * prodCut 0 α β * swap23ᴴ = prodCut 1 α β
      ext t s
      rw [swap23_conj_apply, prodCut, prodCut, Matrix.of_apply, Matrix.of_apply]
      have hx : ∀ r : Q4, side (cutX 0) (r ∘ Equiv.swap 2 3) = side (cutX 1) r := fun r => by
        funext i; fin_cases i <;> rfl
      have hy : ∀ r : Q4, side (cutY 0) (r ∘ Equiv.swap 2 3) = side (cutY 1) r := fun r => by
        funext i; fin_cases i <;> rfl
      rw [hx, hx, hy, hy]
    · refine ⟨0, α, β, hα, hβ, ?_⟩
      change swap23 * prodCut 1 α β * swap23ᴴ = prodCut 0 α β
      ext t s
      rw [swap23_conj_apply, prodCut, prodCut, Matrix.of_apply, Matrix.of_apply]
      have hx : ∀ r : Q4, side (cutX 1) (r ∘ Equiv.swap 2 3) = side (cutX 0) r := fun r => by
        funext i; fin_cases i <;> rfl
      have hy : ∀ r : Q4, side (cutY 1) (r ∘ Equiv.swap 2 3) = side (cutY 0) r := fun r => by
        funext i; fin_cases i <;> rfl
      rw [hx, hx, hy, hy]
    · have hS01 : swap (0 : Fin 2) 1 ∈ Matrix.unitaryGroup Q2 ℂ :=
        permMat_mem_unitaryGroup_of_involutive (fun s => by funext i; simp [Equiv.swap_apply_self])
      refine ⟨2, α, swap (0 : Fin 2) 1 * β * (swap (0 : Fin 2) 1)ᴴ, hα,
        isDensity_conj hS01 hβ, ?_⟩
      change swap23 * prodCut 2 α β * swap23ᴴ =
        prodCut 2 α (swap (0 : Fin 2) 1 * β * (swap (0 : Fin 2) 1)ᴴ)
      ext t s
      rw [swap23_conj_apply, prodCut, prodCut, Matrix.of_apply, Matrix.of_apply]
      have hx : ∀ r : Q4, side (cutX 2) (r ∘ Equiv.swap 2 3) = side (cutX 2) r := fun r => by
        funext i; fin_cases i <;> rfl
      have hconj2 : ∀ a b : Q2,
          (swap (0 : Fin 2) 1 * β * (swap (0 : Fin 2) 1)ᴴ) a b =
            β (a ∘ Equiv.swap 0 1) (b ∘ Equiv.swap 0 1) := by
        intro a b
        have hH : (swap (0 : Fin 2) 1)ᴴ = swap 0 1 :=
          permMat_conjTranspose_of_involutive (fun s => by funext i; simp [Equiv.swap_apply_self])
        rw [hH, swap]
        have h1 : ∀ u v : Q2,
            ((Matrix.of fun s' s => if s' = s ∘ Equiv.swap (0 : Fin 2) 1 then (1 : ℂ) else 0 :
                Matrix Q2 Q2 ℂ) * β) u v = β (u ∘ Equiv.swap 0 1) v := fun u v => by
          rw [Matrix.mul_apply, Finset.sum_eq_single (u ∘ Equiv.swap 0 1)]
          · have : u = (u ∘ Equiv.swap 0 1) ∘ Equiv.swap 0 1 := by funext i; simp
            rw [Matrix.of_apply, ite_eq_left this, one_mul]
          · intro x _ hx
            have : u ≠ x ∘ Equiv.swap 0 1 := fun h => hx (by rw [h]; funext i; simp)
            rw [Matrix.of_apply, ite_eq_right this, zero_mul]
          · simp
        rw [Matrix.mul_apply, Finset.sum_eq_single (b ∘ Equiv.swap 0 1)]
        · rw [h1, Matrix.of_apply, ite_eq_left rfl, mul_one]
        · intro x _ hx; rw [Matrix.of_apply, ite_eq_right hx, mul_zero]
        · simp
      have hy : ∀ r : Q4, side (cutY 2) (r ∘ Equiv.swap 2 3) =
          side (cutY 2) r ∘ Equiv.swap 0 1 := fun r => by
        funext i; fin_cases i <;> rfl
      rw [hx, hx, hconj2, hy, hy]
  have hmem : f M ∈ f '' BiEnt := ⟨M, hM, rfl⟩
  rw [BiEnt, LinearMap.image_convexHull] at hmem
  exact convexHull_mono himg hmem

theorem conj_swap23_mem_biEnt_iff (M : M4) :
    swap23 * M * swap23ᴴ ∈ BiEnt ↔ M ∈ BiEnt := by
  refine ⟨fun h => ?_, conj_swap23_mem_biEnt⟩
  have h2 := conj_swap23_mem_biEnt h
  have heq : swap23 * (swap23 * M * swap23ᴴ) * swap23ᴴ = M := by
    rw [conjTranspose_swap23]
    simp only [← Matrix.mul_assoc, swap23_mul_self, Matrix.one_mul]
    rw [Matrix.mul_assoc M, swap23_mul_self, Matrix.mul_one]
  rwa [heq] at h2

/-- **Left-`SWAP` invariance of the bi-entangling property for noisy two-qubit gates.** -/
theorem noisyChoiOf_swap_left_mem_biEnt_iff (U : Matrix Q2 Q2 ℂ) (p : ℝ) :
    noisyChoiOf (swap (0 : Fin 2) 1 * U) p ∈ BiEnt ↔ noisyChoiOf U p ∈ BiEnt := by
  rw [noisyChoiOf_swap_left, conj_swap23_mem_biEnt_iff]

/-! ### Non-entangling base case (`U = 1`) and explicit entangling Clifford gates -/

/-- The maximally entangled Bell state `|+⟩⟨+| = (|00⟩ + |11⟩)(⟨00| + ⟨11|)/2` on two qubits. -/
noncomputable def bellState : Matrix Q2 Q2 ℂ :=
  ((1 / 2 : ℝ) : ℂ) • vecMulVec (fun y : Q2 => if y 0 = y 1 then (1 : ℂ) else 0)
    (star fun y : Q2 => if y 0 = y 1 then (1 : ℂ) else 0)

theorem isDensity_bellState : IsDensity bellState := by
  refine ⟨(posSemidef_vecMulVec_self_star _).smul (by rw [Complex.nonneg_iff]; norm_num), ?_⟩
  rw [bellState, trace_smul, trace_vecMulVec, dotProduct]
  have hsum : ∑ y : Q2, (if y 0 = y 1 then (1 : ℂ) else 0) *
      star (if y 0 = y 1 then (1 : ℂ) else 0) = 2 := by
    have he : ∀ f : Q2 → ℂ, ∑ y : Q2, f y = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
      intro f
      let e : Q2 ≃ F2 × F2 :=
        { toFun := fun y => (y 0, y 1)
          invFun := fun ab => ![ab.1, ab.2]
          left_inv := fun y => by funext i; fin_cases i <;> rfl
          right_inv := fun ab => by rfl }
      rw [Fintype.sum_equiv e _ (fun ab => f ![ab.1, ab.2]) (fun y => by
        congr 1; funext i; fin_cases i <;> rfl), Fintype.sum_prod_type]
      simp [F2.sum_eq]; ring
    rw [he]
    norm_num
  simp only [Pi.star_apply, hsum, smul_eq_mul]
  norm_num

theorem isDensity_maxMixed : IsDensity (((1 / 4 : ℝ) : ℂ) • (1 : Matrix Q2 Q2 ℂ)) := by
  refine ⟨PosSemidef.one.smul (by rw [Complex.nonneg_iff]; norm_num), ?_⟩
  rw [trace_smul, trace_one]; simp

theorem choiOf_one_eq : choiOf (1 : Matrix Q2 Q2 ℂ) = prodCut 0 bellState bellState := by
  ext t s
  simp only [choiOf, vecMulVec_apply, Pi.star_apply, choiVecOf, Matrix.one_apply,
    prodCut, bellState, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, side, cutX, cutY]
  have h1 : ∀ r : Q4, out r = ref r ↔ r 0 = r 2 ∧ r 1 = r 3 := fun r => by
    constructor
    · intro h; exact ⟨(congrFun h 0).symm, (congrFun h 1).symm⟩
    · rintro ⟨h0, h1⟩; funext i; fin_cases i <;> simp [out, ref, h0, h1]
  simp only [h1, Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases ht0 : t 0 = t 2 <;> by_cases ht1 : t 1 = t 3 <;>
    by_cases hs0 : s 0 = s 2 <;> by_cases hs1 : s 1 = s 3 <;>
    simp [ht0, ht1, hs0, hs1]

theorem depol_2_choiOf_one :
    depol 2 (choiOf (1 : Matrix Q2 Q2 ℂ)) =
      prodCut 0 (((1 / 4 : ℝ) : ℂ) • (1 : Matrix Q2 Q2 ℂ)) bellState := by
  ext t s
  rw [choiOf_one_eq]
  have hs02 : ∀ u v : Q4, side (cutX 0) u = side (cutX 0) v ↔ u 0 = v 0 ∧ u 2 = v 2 := fun u v => by
    constructor
    · intro h; exact ⟨by simpa [side, cutX] using congrFun h 0,
        by simpa [side, cutX] using congrFun h 1⟩
    · rintro ⟨h0, h2⟩; funext i; fin_cases i <;> simp [side, cutX, h0, h2]
  have hbell : ∀ (u v : Q4),
      bellState (side (cutX 0) u) (side (cutX 0) v) =
        ((1 / 2 : ℝ) : ℂ) * ((if u 0 = u 2 then (1 : ℂ) else 0) *
          star (if v 0 = v 2 then (1 : ℂ) else 0)) := fun u v => by
    simp only [bellState, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul,
      side, cutX, Matrix.cons_val_zero, Matrix.cons_val_one]; rfl
  have hside13 : ∀ (u : Q4) (x : F2), side (cutY 0) (Function.update u 2 x) = side (cutY 0) u := by
    intro u x; funext i; fin_cases i <;> simp [side, cutY]
  simp only [depol, prodCut, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    hbell, hside13, Function.update_self,
    Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2), hs02]
  rw [← Finset.sum_mul]
  have hsum : ∑ x : F2,
      ((1 / 2 : ℝ) : ℂ) * ((if t 0 = x then (1 : ℂ) else 0) *
        star (if s 0 = x then (1 : ℂ) else 0)) =
      if t 0 = s 0 then (1 / 2 : ℂ) else 0 := by
    rw [F2.sum_eq]
    rcases F2.eq_zero_or_eq_one (t 0) with ht0 | ht0 <;>
      rcases F2.eq_zero_or_eq_one (s 0) with hs0 | hs0 <;> simp [ht0, hs0]
  rw [hsum]
  by_cases h2 : t 2 = s 2 <;> by_cases h0 : t 0 = s 0 <;> simp [h2, h0]
  ring

theorem depol_3_choiOf_one :
    depol 3 (choiOf (1 : Matrix Q2 Q2 ℂ)) =
      prodCut 0 bellState (((1 / 4 : ℝ) : ℂ) • (1 : Matrix Q2 Q2 ℂ)) := by
  ext t s
  rw [choiOf_one_eq]
  have hs13 : ∀ u v : Q4, side (cutY 0) u = side (cutY 0) v ↔ u 1 = v 1 ∧ u 3 = v 3 := fun u v => by
    constructor
    · intro h; exact ⟨by simpa [side, cutY] using congrFun h 0,
        by simpa [side, cutY] using congrFun h 1⟩
    · rintro ⟨h1, h3⟩; funext i; fin_cases i <;> simp [side, cutY, h1, h3]
  have hbell : ∀ (u v : Q4),
      bellState (side (cutY 0) u) (side (cutY 0) v) =
        ((1 / 2 : ℝ) : ℂ) * ((if u 1 = u 3 then (1 : ℂ) else 0) *
          star (if v 1 = v 3 then (1 : ℂ) else 0)) := fun u v => by
    simp only [bellState, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul,
      side, cutY, Matrix.cons_val_zero, Matrix.cons_val_one]; rfl
  have hside02 : ∀ (u : Q4) (x : F2), side (cutX 0) (Function.update u 3 x) = side (cutX 0) u := by
    intro u x; funext i; fin_cases i <;> simp [side, cutX]
  simp only [depol, prodCut, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    hbell, hside02, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 4) ≠ 3), hs13]
  rw [← Finset.mul_sum]
  have hsum : ∑ x : F2,
      ((1 / 2 : ℝ) : ℂ) * ((if t 1 = x then (1 : ℂ) else 0) *
        star (if s 1 = x then (1 : ℂ) else 0)) =
      if t 1 = s 1 then (1 / 2 : ℂ) else 0 := by
    rw [F2.sum_eq]
    rcases F2.eq_zero_or_eq_one (t 1) with ht1 | ht1 <;>
      rcases F2.eq_zero_or_eq_one (s 1) with hs1 | hs1 <;> simp [ht1, hs1]
  rw [hsum]
  by_cases h3 : t 3 = s 3 <;> by_cases h1 : t 1 = s 1 <;> simp [h3, h1]
  ring

theorem depol_23_choiOf_one :
    depol 2 (depol 3 (choiOf (1 : Matrix Q2 Q2 ℂ))) =
      prodCut 0 (((1 / 4 : ℝ) : ℂ) • (1 : Matrix Q2 Q2 ℂ))
        (((1 / 4 : ℝ) : ℂ) • (1 : Matrix Q2 Q2 ℂ)) := by
  ext t s
  rw [depol_3_choiOf_one]
  have hs02 : ∀ u v : Q4, side (cutX 0) u = side (cutX 0) v ↔ u 0 = v 0 ∧ u 2 = v 2 := fun u v => by
    constructor
    · intro h; exact ⟨by simpa [side, cutX] using congrFun h 0,
        by simpa [side, cutX] using congrFun h 1⟩
    · rintro ⟨h0, h2⟩; funext i; fin_cases i <;> simp [side, cutX, h0, h2]
  have hbell : ∀ (u v : Q4),
      bellState (side (cutX 0) u) (side (cutX 0) v) =
        ((1 / 2 : ℝ) : ℂ) * ((if u 0 = u 2 then (1 : ℂ) else 0) *
          star (if v 0 = v 2 then (1 : ℂ) else 0)) := fun u v => by
    simp only [bellState, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul,
      side, cutX, Matrix.cons_val_zero, Matrix.cons_val_one]; rfl
  have hside13 : ∀ (u : Q4) (x : F2), side (cutY 0) (Function.update u 2 x) = side (cutY 0) u := by
    intro u x; funext i; fin_cases i <;> simp [side, cutY]
  simp only [depol, prodCut, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    hbell, hside13, Function.update_self,
    Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2), hs02]
  rw [← Finset.sum_mul]
  have hsum : ∑ x : F2,
      ((1 / 2 : ℝ) : ℂ) * ((if t 0 = x then (1 : ℂ) else 0) *
        star (if s 0 = x then (1 : ℂ) else 0)) =
      if t 0 = s 0 then (1 / 2 : ℂ) else 0 := by
    rw [F2.sum_eq]
    rcases F2.eq_zero_or_eq_one (t 0) with ht0 | ht0 <;>
      rcases F2.eq_zero_or_eq_one (s 0) with hs0 | hs0 <;> simp [ht0, hs0]
  rw [hsum]
  by_cases h2 : t 2 = s 2 <;> by_cases h0 : t 0 = s 0 <;> simp [h2, h0]
  by_cases hY : side (cutY 0) t = side (cutY 0) s <;> simp [hY]
  ring

/-- **The noisy identity gate is bi-entangling for every noise level `p ∈ [0, 1]`.** -/
theorem noisyChoiOf_one_mem_biEnt {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    noisyChoiOf (1 : Matrix Q2 Q2 ℂ) p ∈ BiEnt := by
  have h1 : choiOf (1 : Matrix Q2 Q2 ℂ) ∈ BiEnt :=
    subset_convexHull ℝ products ⟨0, _, _, isDensity_bellState, isDensity_bellState, choiOf_one_eq⟩
  have h2 : depol 2 (choiOf (1 : Matrix Q2 Q2 ℂ)) ∈ BiEnt :=
    subset_convexHull ℝ products
      ⟨0, _, _, isDensity_maxMixed, isDensity_bellState, depol_2_choiOf_one⟩
  have h3 : depol 3 (choiOf (1 : Matrix Q2 Q2 ℂ)) ∈ BiEnt :=
    subset_convexHull ℝ products
      ⟨0, _, _, isDensity_bellState, isDensity_maxMixed, depol_3_choiOf_one⟩
  have h4 : depol 2 (depol 3 (choiOf (1 : Matrix Q2 Q2 ℂ))) ∈ BiEnt :=
    subset_convexHull ℝ products
      ⟨0, _, _, isDensity_maxMixed, isDensity_maxMixed, depol_23_choiOf_one⟩
  have heq : noisyChoiOf (1 : Matrix Q2 Q2 ℂ) p =
      ((1 - p) ^ 2) • choiOf 1 + (p * (1 - p)) • depol 2 (choiOf 1) +
        (p * (1 - p)) • depol 3 (choiOf 1) + (p ^ 2) • depol 2 (depol 3 (choiOf 1)) := by
    rw [noisyChoiOf, smul_add]; abel
  rw [heq]
  have hmem := (convex_convexHull ℝ products).sum_mem (t := Finset.univ)
    (w := ![(1 - p) ^ 2, p * (1 - p), p * (1 - p), p ^ 2])
    (z := ![choiOf (1 : Matrix Q2 Q2 ℂ), depol 2 (choiOf 1),
      depol 3 (choiOf 1), depol 2 (depol 3 (choiOf 1))])
    (fun i _ => by fin_cases i <;> simp <;> nlinarith)
    (by simp [Fin.sum_univ_four, Fin.isValue]; ring)
    (fun i _ => by fin_cases i <;> simpa using ‹_›)
  change _ ∈ convexHull ℝ products
  simpa [Fin.sum_univ_four, add_assoc] using hmem

/-- **The noisy `SWAP` gate is bi-entangling for every noise level `p ∈ [0, 1]`.** -/
theorem noisyChoiOf_swap_mem_biEnt {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    noisyChoiOf (swap (0 : Fin 2) 1) p ∈ BiEnt := by
  have h := noisyChoiOf_swap_left_mem_biEnt_iff (1 : Matrix Q2 Q2 ℂ) p
  rw [Matrix.mul_one] at h
  exact h.2 (noisyChoiOf_one_mem_biEnt hp0 hp1)

/-- **Exact bi-entangling threshold for `CZ`**: `(8 - 2√6)/5`. -/
theorem noisyChoiOf_cz_mem_biEnt_iff {p : ℝ} (hp1 : p ≤ 1) :
    noisyChoiOf (cz (0 : Fin 2) 1) p ∈ BiEnt ↔ (8 - 2 * Real.sqrt 6) / 5 ≤ p := by
  have hcz : cz (0 : Fin 2) 1 =
      Matrix.piKron ![1, Qubit.hadamard] * cnot 0 1 * Matrix.piKron ![1, Qubit.hadamard] := by
    have hH1 : hadamard (1 : Fin 2) = Matrix.piKron ![1, Qubit.hadamard] := by
      rw [hadamard, Qubit.onSite]; congr 1; funext i; fin_cases i <;> simp
    rw [cz_eq 0 1 (by decide), hH1]
  have hH : Qubit.hadamard ∈ Matrix.unitaryGroup F2 ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    have h1 := hadamard_mem_unitaryGroup (0 : Fin 1)
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, hadamard,
      Qubit.onSite_conjTranspose, Qubit.onSite_mul] at h1
    ext a b
    have h0 := congrFun (congrFun h1 (fun _ => a)) (fun _ => b)
    simpa [Qubit.onSite_apply, Matrix.one_apply, funext_iff] using h0
  rw [hcz, noisyChoiOf_local_mem_biEnt_iff (one_mem _) hH (one_mem _) hH, noisyChoiOf_cnot]
  exact noisyChoi_mem_biEnt_iff hp1

/-- **Exact bi-entangling threshold for `SWAP · CNOT`**: `(8 - 2√6)/5`. -/
theorem noisyChoiOf_swap_cnot_mem_biEnt_iff {p : ℝ} (hp1 : p ≤ 1) :
    noisyChoiOf (swap (0 : Fin 2) 1 * cnot 0 1) p ∈ BiEnt ↔
      (8 - 2 * Real.sqrt 6) / 5 ≤ p := by
  rw [noisyChoiOf_swap_left_mem_biEnt_iff, noisyChoiOf_cnot]
  exact noisyChoi_mem_biEnt_iff hp1

/-- The `iSWAP` gate `|00⟩ ↦ |00⟩, |01⟩ ↦ i|10⟩, |10⟩ ↦ i|01⟩, |11⟩ ↦ |11⟩`. -/
def iSWAP : Matrix Q2 Q2 ℂ :=
  Matrix.of fun t s =>
    if t = s ∘ Equiv.swap 0 1 then (if s 0 = s 1 then 1 else Complex.I) else 0

/-- **Exact bi-entangling threshold for `iSWAP`**: `(8 - 2√6)/5`. -/
theorem noisyChoiOf_iSWAP_mem_biEnt_iff {p : ℝ} (hp1 : p ≤ 1) :
    noisyChoiOf iSWAP p ∈ BiEnt ↔ (8 - 2 * Real.sqrt 6) / 5 ≤ p := by
  let S : Matrix F2 F2 ℂ := Matrix.diagonal fun a : F2 => if a = 0 then 1 else Complex.I
  have hS : S ∈ Matrix.unitaryGroup F2 ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with a
    rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> simp
  have hiSWAP : iSWAP = swap (0 : Fin 2) 1 * (Matrix.piKron ![1, 1] * cz 0 1 *
      Matrix.piKron ![S, S]) := by
    ext t s
    have h11 : Matrix.piKron (![1, 1] : Fin 2 → Matrix F2 F2 ℂ) = 1 := by
      convert Matrix.piKron_one with i; fin_cases i <;> rfl
    have hmul : ∀ u v : Q2,
        (swap (0 : Fin 2) 1 * (cz (0 : Fin 2) 1 * Matrix.piKron ![S, S])) u v =
          (cz (0 : Fin 2) 1 * Matrix.piKron ![S, S]) (u ∘ Equiv.swap 0 1) v := fun u v => by
      rw [Matrix.mul_apply, Finset.sum_eq_single (u ∘ Equiv.swap 0 1)]
      · have : u = (u ∘ Equiv.swap (0 : Fin 2) 1) ∘ Equiv.swap 0 1 := by funext i; simp
        rw [swap, Matrix.of_apply, ite_eq_left this, one_mul]
      · intro x _ hx
        have : u ≠ x ∘ Equiv.swap 0 1 := fun h => hx (by rw [h]; funext i; simp)
        rw [swap, Matrix.of_apply, ite_eq_right this, zero_mul]
      · simp
    rw [h11, Matrix.one_mul, hmul, cz, Matrix.diagonal_mul, Matrix.piKron_apply, Fin.prod_univ_two,
      iSWAP, Matrix.of_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, S, Matrix.diagonal_apply]
    have hiff : t = s ∘ Equiv.swap (0 : Fin 2) 1 ↔ t 1 = s 0 ∧ t 0 = s 1 := by
      constructor
      · intro h; exact ⟨by simpa using congrFun h 1, by simpa using congrFun h 0⟩
      · rintro ⟨h1, h0⟩; funext i; fin_cases i <;> simp [h0, h1]
    simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, hiff]
    rcases F2.eq_zero_or_eq_one (t 0) with ht0 | ht0 <;>
      rcases F2.eq_zero_or_eq_one (t 1) with ht1 | ht1 <;>
      rcases F2.eq_zero_or_eq_one (s 0) with hs0 | hs0 <;>
      rcases F2.eq_zero_or_eq_one (s 1) with hs1 | hs1 <;>
      simp [ht0, ht1, hs0, hs1, show (1 : F2).val = 1 from rfl]
  rw [hiSWAP, noisyChoiOf_swap_left_mem_biEnt_iff,
    noisyChoiOf_local_mem_biEnt_iff (one_mem _) (one_mem _) hS hS]
  exact noisyChoiOf_cz_mem_biEnt_iff hp1

/-! ### Four-double-coset decomposition of `Sp(4, F₂)` -/

/-- Reindexing `Fin 2 × Fin 2 ≃ Fin 2 ⊕ Fin 2` grouping each qubit's `(X, Z)` pair together. -/
def qubitEquiv : Fin 2 × Fin 2 ≃ Fin 2 ⊕ Fin 2 where
  toFun qi := if qi.2 = 0 then Sum.inl qi.1 else Sum.inr qi.1
  invFun s := Sum.elim (fun q => (q, 0)) (fun q => (q, 1)) s
  left_inv qi := by
    rcases qi with ⟨q, i⟩
    fin_cases i <;> rfl
  right_inv s := by
    cases s <;> rfl

/-- The `(p, q)` qubit `2×2` block of a `4×4` binary symplectic matrix. -/
def block (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F2) (p q : Fin 2) :
    Matrix (Fin 2) (Fin 2) F2 :=
  Matrix.of fun i j => M (qubitEquiv (p, i)) (qubitEquiv (q, j))

/-- Rebuilding a `4×4` binary matrix from its four `2×2` qubit blocks. -/
def ofBlocks (A B C D : Matrix (Fin 2) (Fin 2) F2) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F2 :=
  Matrix.of fun r c =>
    let p := (qubitEquiv.symm r).1
    let i := (qubitEquiv.symm r).2
    let q := (qubitEquiv.symm c).1
    let j := (qubitEquiv.symm c).2
    (if p = 0 then (if q = 0 then A else B) else (if q = 0 then C else D)) i j

theorem block_ext {M N : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F2}
    (h : ∀ p q : Fin 2, block M p q = block N p q) : M = N := by
  ext r c
  have hr := qubitEquiv.apply_symm_apply r
  have hc := qubitEquiv.apply_symm_apply c
  rw [← hr, ← hc]
  exact congrFun (congrFun (h (qubitEquiv.symm r).1 (qubitEquiv.symm c).1)
    (qubitEquiv.symm r).2) (qubitEquiv.symm c).2

theorem block_mul (M N : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F2) (p q : Fin 2) :
    block (M * N) p q = block M p 0 * block N 0 q + block M p 1 * block N 1 q := by
  ext i j
  simp only [block, Matrix.of_apply, Matrix.mul_apply, Matrix.add_apply]
  rw [Fintype.sum_equiv qubitEquiv.symm _ (fun rk =>
      M (qubitEquiv (p, i)) (qubitEquiv rk) * N (qubitEquiv rk) (qubitEquiv (q, j)))
      (fun x => by simp)]
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]

theorem block_transpose (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F2) (p q : Fin 2) :
    block Mᵀ p q = (block M q p)ᵀ := rfl

/-- The `2×2` symplectic form `J₂ = [[0, 1], [1, 0]]` over `F₂`. -/
def J2 : Matrix (Fin 2) (Fin 2) F2 := !![0, 1; 1, 0]

/-- The `2×2` Hadamard symplectic matrix `[[0, 1], [1, 0]]`. -/
def h2 : Matrix (Fin 2) (Fin 2) F2 := !![0, 1; 1, 0]

/-- The `2×2` phase-gate symplectic matrix `[[1, 0], [1, 1]]`. -/
def s2 : Matrix (Fin 2) (Fin 2) F2 := !![1, 0; 1, 1]

/-- The rank-1 elementary matrix `E₀₀`. -/
def E00 : Matrix (Fin 2) (Fin 2) F2 := !![1, 0; 0, 0]

/-- The rank-1 elementary matrix `E₁₁`. -/
def E11 : Matrix (Fin 2) (Fin 2) F2 := !![0, 0; 0, 1]

/-- All 6 elements of `Sp(2, F₂) = GL₂(F₂)` as words in `h2` and `s2`. -/
def sqSymp : Fin 6 → Matrix (Fin 2) (Fin 2) F2 :=
  ![1, h2, s2, h2 * s2, s2 * h2, h2 * s2 * h2]

theorem block_J_00 : block (Matrix.J (Fin 2) F2) 0 0 = J2 := by decide
theorem block_J_01 : block (Matrix.J (Fin 2) F2) 0 1 = 0 := by decide
theorem block_J_10 : block (Matrix.J (Fin 2) F2) 1 0 = 0 := by decide
theorem block_J_11 : block (Matrix.J (Fin 2) F2) 1 1 = J2 := by decide

theorem symplectic_block_eqs {M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F2}
    (hM : M ∈ Matrix.symplecticGroup (Fin 2) F2) :
    (block M 0 0)ᵀ * J2 * block M 0 0 + (block M 1 0)ᵀ * J2 * block M 1 0 = J2 ∧
    (block M 0 0)ᵀ * J2 * block M 0 1 + (block M 1 0)ᵀ * J2 * block M 1 1 = 0 ∧
    (block M 0 1)ᵀ * J2 * block M 0 1 + (block M 1 1)ᵀ * J2 * block M 1 1 = J2 := by
  have hJ : Mᵀ * Matrix.J (Fin 2) F2 * M = Matrix.J (Fin 2) F2 :=
    SymplecticGroup.mem_iff'.mp hM
  have hblock : ∀ p q : Fin 2,
      (block M 0 p)ᵀ * J2 * block M 0 q + (block M 1 p)ᵀ * J2 * block M 1 q =
        block (Matrix.J (Fin 2) F2) p q := fun p q => by
    have := congrArg (fun X => block X p q) hJ
    rw [block_mul, block_mul, block_mul, block_transpose, block_transpose,
      block_J_00, block_J_01, block_J_10, block_J_11] at this
    simpa using this
  exact ⟨by simpa [block_J_00] using hblock 0 0,
    by simpa [block_J_01] using hblock 0 1,
    by simpa [block_J_11] using hblock 1 1⟩

theorem mat2_eq (A : Matrix (Fin 2) (Fin 2) F2) :
    A = !![A 0 0, A 0 1; A 1 0, A 1 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem J2_mul_J2 : J2 * J2 = 1 := by decide +kernel

theorem J2_ne_zero : J2 ≠ 0 := by decide +kernel

theorem e00_symp_zero : E00ᵀ * J2 * E00 = 0 := by decide +kernel

theorem e11_symp_zero : E11ᵀ * J2 * E11 = 0 := by decide +kernel

theorem J2_mul_e00T_mul_J2 : J2 * E00ᵀ * J2 = E11 := by decide +kernel

theorem exists_sqSymp_inv (k : Fin 6) : ∃ k' : Fin 6, sqSymp k' * sqSymp k = 1 := by
  revert k; decide +kernel

theorem exists_sqSymp_mul (k₁ k₂ : Fin 6) : ∃ k : Fin 6, sqSymp k₁ * sqSymp k₂ = sqSymp k := by
  revert k₁ k₂; decide +kernel

theorem sqSymp_mem_sl2 (k : Fin 6) : (sqSymp k)ᵀ * J2 * sqSymp k = J2 := by
  revert k; decide +kernel

theorem forall_sl2_mem_sqSymp (X : Matrix (Fin 2) (Fin 2) F2) (hX : Xᵀ * J2 * X = J2) :
    ∃ k : Fin 6, sqSymp k = X := by
  rw [mat2_eq X] at hX ⊢
  generalize X 0 0 = a at hX ⊢; generalize X 0 1 = b at hX ⊢
  generalize X 1 0 = c at hX ⊢; generalize X 1 1 = d at hX ⊢
  revert a b c d hX; decide +kernel

theorem mat2_normal_form (C : Matrix (Fin 2) (Fin 2) F2) :
    ∃ k₁ k₂ : Fin 6, sqSymp k₁ * C * sqSymp k₂ = 0 ∨
      sqSymp k₁ * C * sqSymp k₂ = E00 ∨ sqSymp k₁ * C * sqSymp k₂ = 1 := by
  rw [mat2_eq C]
  generalize C 0 0 = a; generalize C 0 1 = b; generalize C 1 0 = c; generalize C 1 1 = d
  revert a b c d; decide +kernel

theorem mul_e11_symp_zero (D : Matrix (Fin 2) (Fin 2) F2) :
    (E11 * D)ᵀ * J2 * (E11 * D) = 0 := by
  rw [transpose_mul]
  calc Dᵀ * E11ᵀ * J2 * (E11 * D) = Dᵀ * (E11ᵀ * J2 * E11) * D := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [e11_symp_zero, Matrix.mul_zero, Matrix.zero_mul]

theorem zero_of_sl2_mul (A B : Matrix (Fin 2) (Fin 2) F2)
    (hA : Aᵀ * J2 * A = J2) (hAB : Aᵀ * J2 * B = 0) : B = 0 := by
  have hL : (J2 * Aᵀ * J2) * A = 1 := by
    calc (J2 * Aᵀ * J2) * A = J2 * (Aᵀ * J2 * A) := by simp only [Matrix.mul_assoc]
      _ = J2 * J2 := by rw [hA]
      _ = 1 := J2_mul_J2
  have hR : A * (J2 * Aᵀ * J2) = 1 := mul_eq_one_comm.mp hL
  calc B = (A * (J2 * Aᵀ * J2)) * B := by rw [hR, Matrix.one_mul]
    _ = A * J2 * (Aᵀ * J2 * B) := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hAB, Matrix.mul_zero]

theorem eq_e11_mul_of_cnot_block (B D : Matrix (Fin 2) (Fin 2) F2)
    (h : J2 * B + E00ᵀ * J2 * D = 0) : B = E11 * D := by
  have h1 := congrArg (J2 * ·) h
  rw [Matrix.mul_add, Matrix.mul_zero, ← Matrix.mul_assoc J2 J2, J2_mul_J2, Matrix.one_mul,
    show J2 * (E00ᵀ * J2 * D) = (J2 * E00ᵀ * J2) * D by simp only [Matrix.mul_assoc],
    J2_mul_e00T_mul_J2] at h1
  ext i j
  have hij := congrFun (congrFun h1 i) j
  simp only [Matrix.add_apply, Matrix.zero_apply] at hij
  have hadd : ∀ x y : F2, x + y = 0 → x = y := by decide
  exact hadd _ _ hij

theorem not_sl2_of_symp_zero (A : Matrix (Fin 2) (Fin 2) F2)
    (hA : Aᵀ * J2 * A = 0) (k₁ k₂ : Fin 6) : sqSymp k₁ * A * sqSymp k₂ ≠ 1 := by
  intro h1
  have hJ : (sqSymp k₁ * A * sqSymp k₂)ᵀ * J2 * (sqSymp k₁ * A * sqSymp k₂) = J2 := by
    rw [h1, transpose_one, Matrix.one_mul, Matrix.mul_one]
  have h0 : (sqSymp k₁ * A * sqSymp k₂)ᵀ * J2 * (sqSymp k₁ * A * sqSymp k₂) = 0 := by
    simp only [transpose_mul]
    calc (sqSymp k₂)ᵀ * (Aᵀ * (sqSymp k₁)ᵀ) * J2 * (sqSymp k₁ * A * sqSymp k₂)
        = (sqSymp k₂)ᵀ * (Aᵀ * ((sqSymp k₁)ᵀ * J2 * sqSymp k₁) * A) * sqSymp k₂ := by
            simp only [Matrix.mul_assoc]
      _ = (sqSymp k₂)ᵀ * (Aᵀ * J2 * A) * sqSymp k₂ := by rw [sqSymp_mem_sl2]
      _ = 0 := by rw [hA, Matrix.mul_zero, Matrix.zero_mul]
  exact J2_ne_zero (hJ.symm.trans h0)

/-- The local block-diagonal symplectic matrix `diag(sqSymp k₀, sqSymp k₁)`. -/
def localSymp (k₀ k₁ : Fin 6) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F2 :=
  ofBlocks (sqSymp k₀) 0 0 (sqSymp k₁)

/-- The symplectic matrix of `CNOT 0 1`. -/
def sympCNOT : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F2 := ofBlocks 1 E11 E00 1

/-- The symplectic matrix of `SWAP 0 1`. -/
def sympSWAP : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F2 := ofBlocks 0 1 1 0

theorem block_ofBlocks (A B C D : Matrix (Fin 2) (Fin 2) F2) :
    block (ofBlocks A B C D) 0 0 = A ∧ block (ofBlocks A B C D) 0 1 = B ∧
    block (ofBlocks A B C D) 1 0 = C ∧ block (ofBlocks A B C D) 1 1 = D := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext i j; simp [block, ofBlocks])

theorem localSymp_mem (k₀ k₁ : Fin 6) : localSymp k₀ k₁ ∈ Matrix.symplecticGroup (Fin 2) F2 := by
  rw [SymplecticGroup.mem_iff']
  apply block_ext
  intro p q
  rw [block_mul, block_mul, block_mul, block_transpose, block_transpose,
    block_J_00, block_J_01, block_J_10, block_J_11]
  have hb := block_ofBlocks (sqSymp k₀) 0 0 (sqSymp k₁)
  fin_cases p <;> fin_cases q <;>
    simp [localSymp, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, sqSymp_mem_sl2,
      block_J_00, block_J_01, block_J_10, block_J_11]

theorem sympSWAP_mem : sympSWAP ∈ Matrix.symplecticGroup (Fin 2) F2 := by
  rw [SymplecticGroup.mem_iff']; decide

theorem sympSWAP_mul_self : sympSWAP * sympSWAP = 1 := by decide

theorem localSymp_mul (a₀ a₁ b₀ b₁ : Fin 6) :
    ∃ c₀ c₁ : Fin 6, localSymp a₀ a₁ * localSymp b₀ b₁ = localSymp c₀ c₁ := by
  obtain ⟨c₀, hc₀⟩ := exists_sqSymp_mul a₀ b₀
  obtain ⟨c₁, hc₁⟩ := exists_sqSymp_mul a₁ b₁
  refine ⟨c₀, c₁, block_ext fun p q => ?_⟩
  rw [block_mul]
  have h1 := block_ofBlocks (sqSymp a₀) 0 0 (sqSymp a₁)
  have h2 := block_ofBlocks (sqSymp b₀) 0 0 (sqSymp b₁)
  have h3 := block_ofBlocks (sqSymp c₀) 0 0 (sqSymp c₁)
  fin_cases p <;> fin_cases q <;>
    simp [localSymp, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2,
      h2.1, h2.2.1, h2.2.2.1, h2.2.2.2, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2, hc₀, hc₁]

theorem localSymp_inv (a₀ a₁ : Fin 6) :
    ∃ b₀ b₁ : Fin 6, localSymp b₀ b₁ * localSymp a₀ a₁ = 1 ∧
      localSymp a₀ a₁ * localSymp b₀ b₁ = 1 := by
  obtain ⟨b₀, hb₀⟩ := exists_sqSymp_inv a₀
  obtain ⟨b₁, hb₁⟩ := exists_sqSymp_inv a₁
  have h1 : localSymp b₀ b₁ * localSymp a₀ a₁ = 1 := by
    apply block_ext; intro p q
    rw [block_mul]
    have ha := block_ofBlocks (sqSymp a₀) 0 0 (sqSymp a₁)
    have hb := block_ofBlocks (sqSymp b₀) 0 0 (sqSymp b₁)
    have hone : block (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F2) 0 0 = 1 ∧
        block (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F2) 0 1 = 0 ∧
        block (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F2) 1 0 = 0 ∧
        block (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F2) 1 1 = 1 := by decide
    fin_cases p <;> fin_cases q <;>
      simp [localSymp, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2,
        hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, hone.1, hone.2.1, hone.2.2.1, hone.2.2.2, hb₀, hb₁]
  exact ⟨b₀, b₁, h1, mul_eq_one_comm.mp h1⟩

/-- Helper: decompose a symplectic matrix whose `(1, 0)` block is `0` or `E00`. -/
private theorem symplectic_decomp_of_block10 {M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F2}
    (hM : M ∈ Matrix.symplecticGroup (Fin 2) F2)
    (hC : block M 1 0 = 0 ∨ block M 1 0 = E00) :
    ∃ (l₀ l₁ r₀ r₁ : Fin 6),
      M = localSymp l₀ l₁ * 1 * localSymp r₀ r₁ ∨
      M = localSymp l₀ l₁ * sympCNOT * localSymp r₀ r₁ := by
  obtain ⟨h00, h01, h11⟩ := symplectic_block_eqs hM
  rcases hC with hC0 | hCE
  · rw [hC0, transpose_zero, Matrix.zero_mul, Matrix.zero_mul, add_zero] at h00 h01
    have hB0 : block M 0 1 = 0 := zero_of_sl2_mul _ _ h00 h01
    rw [hB0, transpose_zero, Matrix.zero_mul, Matrix.zero_mul, zero_add] at h11
    obtain ⟨a, ha⟩ := forall_sl2_mem_sqSymp _ h00
    obtain ⟨d, hd⟩ := forall_sl2_mem_sqSymp _ h11
    refine ⟨a, d, 0, 0, Or.inl ?_⟩
    have h0 : localSymp 0 0 = 1 := by decide
    rw [Matrix.mul_one, h0, Matrix.mul_one]
    apply block_ext; intro p q
    have hb := block_ofBlocks (sqSymp a) 0 0 (sqSymp d)
    fin_cases p <;> fin_cases q <;> dsimp only [Fin.zero_eta, Fin.mk_one]
    · rw [localSymp, hb.1, ha]
    · rw [localSymp, hb.2.1, hB0]
    · rw [localSymp, hb.2.2.1, hC0]
    · rw [localSymp, hb.2.2.2, hd]
  · rw [hCE, e00_symp_zero, add_zero] at h00
    obtain ⟨a, ha⟩ := forall_sl2_mem_sqSymp _ h00
    obtain ⟨aInv, haInv⟩ := exists_sqSymp_inv a
    let N := localSymp aInv 0 * M
    have hNmem : N ∈ Matrix.symplecticGroup (Fin 2) F2 :=
      mul_mem (localSymp_mem aInv 0) hM
    have hN00 : block N 0 0 = 1 := by
      rw [block_mul]
      have hb := block_ofBlocks (sqSymp aInv) 0 0 (sqSymp 0)
      rw [localSymp, hb.1, hb.2.1, Matrix.zero_mul, add_zero, ← ha, haInv]
    have hN10 : block N 1 0 = E00 := by
      rw [block_mul]
      have hb := block_ofBlocks (sqSymp aInv) 0 0 (sqSymp 0)
      rw [localSymp, hb.2.2.1, hb.2.2.2, Matrix.zero_mul, zero_add,
        show sqSymp 0 = 1 from rfl, Matrix.one_mul, hCE]
    obtain ⟨-, hN01, hN11⟩ := symplectic_block_eqs hNmem
    rw [hN00, transpose_one, Matrix.one_mul, hN10] at hN01
    have hNB : block N 0 1 = E11 * block N 1 1 := eq_e11_mul_of_cnot_block _ _ hN01
    rw [hNB, mul_e11_symp_zero, zero_add] at hN11
    obtain ⟨d, hd⟩ := forall_sl2_mem_sqSymp _ hN11
    have hN_eq : N = sympCNOT * localSymp 0 d := by
      apply block_ext; intro p q
      rw [block_mul sympCNOT (localSymp 0 d)]
      have hc := block_ofBlocks (1 : Matrix (Fin 2) (Fin 2) F2) E11 E00 1
      have hd' := block_ofBlocks (sqSymp 0) 0 0 (sqSymp d)
      fin_cases p <;> fin_cases q <;> dsimp only [Fin.zero_eta, Fin.mk_one]
      · simp only [sympCNOT, localSymp]
        rw [hc.1, hc.2.1, hd'.1, hd'.2.2.1,
          show sqSymp 0 = 1 from rfl, Matrix.mul_zero, add_zero, Matrix.one_mul, hN00]
      · simp only [sympCNOT, localSymp]
        rw [hc.1, hc.2.1, hd'.2.1, hd'.2.2.2, Matrix.mul_zero]
        simp only [zero_add, hNB, hd]
      · simp only [sympCNOT, localSymp]
        rw [hc.2.2.1, hc.2.2.2, hd'.1, hd'.2.2.1,
          show sqSymp 0 = 1 from rfl, Matrix.mul_zero, add_zero, Matrix.mul_one, hN10]
      · simp only [sympCNOT, localSymp]
        rw [hc.2.2.1, hc.2.2.2, hd'.2.1, hd'.2.2.2, Matrix.mul_zero]
        simp only [zero_add, Matrix.one_mul, hd]
    have hMa : localSymp a 0 * localSymp aInv 0 = 1 := by
      have haInv' : sqSymp a * sqSymp aInv = 1 := mul_eq_one_comm.mp haInv
      apply block_ext; intro p q
      rw [block_mul]
      have h1 := block_ofBlocks (sqSymp a) 0 0 (sqSymp 0)
      have h2 := block_ofBlocks (sqSymp aInv) 0 0 (sqSymp 0)
      have hone : block (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F2) 0 0 = 1 ∧
          block (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F2) 0 1 = 0 ∧
          block (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F2) 1 0 = 0 ∧
          block (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F2) 1 1 = 1 := by decide
      fin_cases p <;> fin_cases q <;> dsimp only [Fin.zero_eta, Fin.mk_one]
      · simp only [localSymp]
        rw [h1.1, h1.2.1, h2.1, h2.2.2.1, hone.1,
          Matrix.zero_mul, add_zero, haInv']
      · simp only [localSymp]
        rw [h1.1, h1.2.1, h2.2.1, h2.2.2.2, hone.2.1,
          Matrix.mul_zero, Matrix.zero_mul, add_zero]
      · simp only [localSymp]
        rw [h1.2.2.1, h1.2.2.2, h2.1, h2.2.2.1, hone.2.2.1,
          Matrix.mul_zero, Matrix.zero_mul, add_zero]
      · simp only [localSymp]
        rw [h1.2.2.1, h1.2.2.2, h2.2.1, h2.2.2.2, hone.2.2.2,
          show sqSymp 0 = 1 from rfl, Matrix.zero_mul, zero_add, Matrix.one_mul]
    refine ⟨a, 0, 0, d, Or.inr ?_⟩
    calc M = localSymp a 0 * N := by simp only [N, ← Matrix.mul_assoc, hMa, Matrix.one_mul]
      _ = localSymp a 0 * sympCNOT * localSymp 0 d := by rw [hN_eq, Matrix.mul_assoc]

/-- **Four-double-coset decomposition of `Sp(4, F₂)`**: every binary symplectic matrix on two
qubits is `localSymp l₀ l₁ * V * localSymp r₀ r₁` with
`V ∈ {1, sympSWAP, sympCNOT, sympSWAP * sympCNOT}`. -/
theorem symplectic_fin2_decomp (M : Matrix.symplecticGroup (Fin 2) F2) :
    ∃ (l₀ l₁ r₀ r₁ : Fin 6),
      (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F2) =
        localSymp l₀ l₁ * 1 * localSymp r₀ r₁ ∨
      (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F2) =
        localSymp l₀ l₁ * sympSWAP * localSymp r₀ r₁ ∨
      (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F2) =
        localSymp l₀ l₁ * sympCNOT * localSymp r₀ r₁ ∨
      (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F2) =
        localSymp l₀ l₁ * (sympSWAP * sympCNOT) * localSymp r₀ r₁ := by
  obtain ⟨k₁, k₂, hk⟩ := mat2_normal_form (block M.val 1 0)
  let M' := localSymp 0 k₁ * M.val * localSymp k₂ 0
  have hM'mem : M' ∈ Matrix.symplecticGroup (Fin 2) F2 :=
    mul_mem (mul_mem (localSymp_mem 0 k₁) M.property) (localSymp_mem k₂ 0)
  have hM'10 : block M' 1 0 = sqSymp k₁ * block M.val 1 0 * sqSymp k₂ := by
    rw [block_mul, block_mul]
    have h1 := block_ofBlocks (sqSymp 0) 0 0 (sqSymp k₁)
    have h2 := block_ofBlocks (sqSymp k₂) 0 0 (sqSymp 0)
    simp [localSymp, h1.2.2.1, h1.2.2.2, h2.1, h2.2.2.1]
  have hlift : ∀ (V : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F2) (a₀ a₁ b₀ b₁ : Fin 6),
      M' = localSymp a₀ a₁ * V * localSymp b₀ b₁ →
      ∃ l₀ l₁ r₀ r₁ : Fin 6, M.val = localSymp l₀ l₁ * V * localSymp r₀ r₁ := by
    intro V a₀ a₁ b₀ b₁ hEq
    obtain ⟨u₀, u₁, huL, -⟩ := localSymp_inv 0 k₁
    obtain ⟨v₀, v₁, -, hvR⟩ := localSymp_inv k₂ 0
    obtain ⟨l₀, l₁, hl⟩ := localSymp_mul u₀ u₁ a₀ a₁
    obtain ⟨r₀, r₁, hr⟩ := localSymp_mul b₀ b₁ v₀ v₁
    refine ⟨l₀, l₁, r₀, r₁, ?_⟩
    calc M.val = localSymp u₀ u₁ * M' * localSymp v₀ v₁ := by
          simp only [M', Matrix.mul_assoc, hvR, Matrix.mul_one]
          rw [← Matrix.mul_assoc (localSymp u₀ u₁), huL, Matrix.one_mul]
      _ = (localSymp u₀ u₁ * localSymp a₀ a₁) * V * (localSymp b₀ b₁ * localSymp v₀ v₁) := by
          rw [hEq]; simp only [Matrix.mul_assoc]
      _ = localSymp l₀ l₁ * V * localSymp r₀ r₁ := by rw [hl, hr]
  rcases hk with h0 | hE | h1
  · obtain ⟨a₀, a₁, b₀, b₁, hdec | hdec⟩ :=
      symplectic_decomp_of_block10 hM'mem (Or.inl (hM'10.trans h0))
    · obtain ⟨l₀, l₁, r₀, r₁, hM⟩ := hlift 1 a₀ a₁ b₀ b₁ hdec
      exact ⟨l₀, l₁, r₀, r₁, Or.inl hM⟩
    · obtain ⟨l₀, l₁, r₀, r₁, hM⟩ := hlift sympCNOT a₀ a₁ b₀ b₁ hdec
      exact ⟨l₀, l₁, r₀, r₁, Or.inr (Or.inr (Or.inl hM))⟩
  · obtain ⟨a₀, a₁, b₀, b₁, hdec | hdec⟩ :=
      symplectic_decomp_of_block10 hM'mem (Or.inr (hM'10.trans hE))
    · obtain ⟨l₀, l₁, r₀, r₁, hM⟩ := hlift 1 a₀ a₁ b₀ b₁ hdec
      exact ⟨l₀, l₁, r₀, r₁, Or.inl hM⟩
    · obtain ⟨l₀, l₁, r₀, r₁, hM⟩ := hlift sympCNOT a₀ a₁ b₀ b₁ hdec
      exact ⟨l₀, l₁, r₀, r₁, Or.inr (Or.inr (Or.inl hM))⟩
  · have hM'00_symp : (block M' 0 0)ᵀ * J2 * block M' 0 0 = 0 := by
      have h00 := (symplectic_block_eqs hM'mem).1
      rw [hM'10, h1, transpose_one, Matrix.one_mul, Matrix.mul_one] at h00
      have hadd := congrArg (· + J2) h00
      have hJ2 : J2 + J2 = 0 := by decide
      simpa [add_assoc, hJ2] using hadd
    let S := sympSWAP * M'
    have hSmem : S ∈ Matrix.symplecticGroup (Fin 2) F2 :=
      mul_mem sympSWAP_mem hM'mem
    have hS10 : block S 1 0 = block M' 0 0 := by
      rw [block_mul]
      have hs := block_ofBlocks (0 : Matrix (Fin 2) (Fin 2) F2) 1 1 0
      simp [sympSWAP, hs.2.2.1, hs.2.2.2]
    obtain ⟨j₁, j₂, hj⟩ := mat2_normal_form (block S 1 0)
    have hj' : sqSymp j₁ * block S 1 0 * sqSymp j₂ = 0 ∨
        sqSymp j₁ * block S 1 0 * sqSymp j₂ = E00 := by
      rcases hj with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exfalso; exact not_sl2_of_symp_zero _ hM'00_symp j₁ j₂ (hS10 ▸ h)
    let S' := localSymp 0 j₁ * S * localSymp j₂ 0
    have hS'mem : S' ∈ Matrix.symplecticGroup (Fin 2) F2 :=
      mul_mem (mul_mem (localSymp_mem 0 j₁) hSmem) (localSymp_mem j₂ 0)
    have hS'10 : block S' 1 0 = 0 ∨ block S' 1 0 = E00 := by
      have hb : block S' 1 0 = sqSymp j₁ * block S 1 0 * sqSymp j₂ := by
        rw [block_mul, block_mul]
        have h1' := block_ofBlocks (sqSymp 0) 0 0 (sqSymp j₁)
        have h2' := block_ofBlocks (sqSymp j₂) 0 0 (sqSymp 0)
        simp [localSymp, h1'.2.2.1, h1'.2.2.2, h2'.1, h2'.2.2.1]
      rwa [hb]
    obtain ⟨a₀, a₁, b₀, b₁, hS'dec⟩ := symplectic_decomp_of_block10 hS'mem hS'10
    obtain ⟨u₀, u₁, huL, -⟩ := localSymp_inv 0 j₁
    obtain ⟨v₀, v₁, -, hvR⟩ := localSymp_inv j₂ 0
    obtain ⟨p₀, p₁, hp⟩ := localSymp_mul u₀ u₁ a₀ a₁
    obtain ⟨q₀, q₁, hq⟩ := localSymp_mul b₀ b₁ v₀ v₁
    have hS_comm : sympSWAP * localSymp p₀ p₁ = localSymp p₁ p₀ * sympSWAP := by
      apply block_ext; intro p q
      rw [block_mul, block_mul]
      have hs := block_ofBlocks (0 : Matrix (Fin 2) (Fin 2) F2) 1 1 0
      have h1' := block_ofBlocks (sqSymp p₀) 0 0 (sqSymp p₁)
      have h2' := block_ofBlocks (sqSymp p₁) 0 0 (sqSymp p₀)
      fin_cases p <;> fin_cases q <;>
        simp [sympSWAP, localSymp, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2,
          h1'.1, h1'.2.1, h1'.2.2.1, h1'.2.2.2, h2'.1, h2'.2.1, h2'.2.2.1, h2'.2.2.2]
    rcases hS'dec with hS'1 | hS'C
    · have hM'_eq : M' = localSymp p₁ p₀ * sympSWAP * localSymp q₀ q₁ := by
        have hSeq : S = localSymp p₀ p₁ * 1 * localSymp q₀ q₁ := by
          calc S = localSymp u₀ u₁ * S' * localSymp v₀ v₁ := by
                simp only [S', Matrix.mul_assoc, hvR, Matrix.mul_one]
                rw [← Matrix.mul_assoc (localSymp u₀ u₁), huL, Matrix.one_mul]
            _ = (localSymp u₀ u₁ * localSymp a₀ a₁) * 1 * (localSymp b₀ b₁ * localSymp v₀ v₁) := by
                rw [hS'1]; simp only [Matrix.mul_assoc]
            _ = localSymp p₀ p₁ * 1 * localSymp q₀ q₁ := by rw [hp, hq]
        calc M' = sympSWAP * S := by rw [← Matrix.mul_assoc, sympSWAP_mul_self, Matrix.one_mul]
          _ = (sympSWAP * localSymp p₀ p₁) * localSymp q₀ q₁ := by
                rw [hSeq, Matrix.mul_one, Matrix.mul_assoc]
          _ = localSymp p₁ p₀ * sympSWAP * localSymp q₀ q₁ := by rw [hS_comm]
      obtain ⟨l₀, l₁, r₀, r₁, hM⟩ := hlift sympSWAP p₁ p₀ q₀ q₁ hM'_eq
      exact ⟨l₀, l₁, r₀, r₁, Or.inr (Or.inl hM)⟩
    · have hM'_eq : M' = localSymp p₁ p₀ * (sympSWAP * sympCNOT) * localSymp q₀ q₁ := by
        have hSeq : S = localSymp p₀ p₁ * sympCNOT * localSymp q₀ q₁ := by
          calc S = localSymp u₀ u₁ * S' * localSymp v₀ v₁ := by
                simp only [S', Matrix.mul_assoc, hvR, Matrix.mul_one]
                rw [← Matrix.mul_assoc (localSymp u₀ u₁), huL, Matrix.one_mul]
            _ = (localSymp u₀ u₁ * localSymp a₀ a₁) * sympCNOT *
                (localSymp b₀ b₁ * localSymp v₀ v₁) := by
                rw [hS'C]; simp only [Matrix.mul_assoc]
            _ = localSymp p₀ p₁ * sympCNOT * localSymp q₀ q₁ := by rw [hp, hq]
        calc M' = sympSWAP * S := by rw [← Matrix.mul_assoc, sympSWAP_mul_self, Matrix.one_mul]
          _ = (sympSWAP * localSymp p₀ p₁) * sympCNOT * localSymp q₀ q₁ := by
                rw [hSeq]; simp only [Matrix.mul_assoc]
          _ = localSymp p₁ p₀ * (sympSWAP * sympCNOT) * localSymp q₀ q₁ := by
                rw [hS_comm]; simp only [Matrix.mul_assoc]
      obtain ⟨l₀, l₁, r₀, r₁, hM⟩ := hlift (sympSWAP * sympCNOT) p₁ p₀ q₀ q₁ hM'_eq
      exact ⟨l₀, l₁, r₀, r₁, Or.inr (Or.inr (Or.inr hM))⟩

/-- A `4×4` binary symplectic matrix is non-entangling when it is block-diagonal (local) or
block-antidiagonal (swapped local). -/
def isNonEntanglingSymp (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F2) : Prop :=
  (block M 0 1 = 0 ∧ block M 1 0 = 0) ∨ (block M 0 0 = 0 ∧ block M 1 1 = 0)

theorem isNonEntanglingSymp_local (l₀ l₁ r₀ r₁ : Fin 6) :
    isNonEntanglingSymp (localSymp l₀ l₁ * 1 * localSymp r₀ r₁) := by
  left
  obtain ⟨c₀, c₁, hc⟩ := localSymp_mul l₀ l₁ r₀ r₁
  rw [Matrix.mul_one, hc]
  have hb := block_ofBlocks (sqSymp c₀) 0 0 (sqSymp c₁)
  exact ⟨hb.2.1, hb.2.2.1⟩

theorem isNonEntanglingSymp_swap (l₀ l₁ r₀ r₁ : Fin 6) :
    isNonEntanglingSymp (localSymp l₀ l₁ * sympSWAP * localSymp r₀ r₁) := by
  right
  have h1 := block_ofBlocks (sqSymp l₀) 0 0 (sqSymp l₁)
  have h2 := block_ofBlocks (0 : Matrix (Fin 2) (Fin 2) F2) 1 1 0
  have h3 := block_ofBlocks (sqSymp r₀) 0 0 (sqSymp r₁)
  constructor <;> (rw [block_mul, block_mul, block_mul]; simp [localSymp, sympSWAP,
    h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2,
    h3.1, h3.2.1, h3.2.2.1, h3.2.2.2])

theorem not_isNonEntanglingSymp_cnot (l₀ l₁ r₀ r₁ : Fin 6) :
    ¬ isNonEntanglingSymp (localSymp l₀ l₁ * sympCNOT * localSymp r₀ r₁) := by
  have hne : ∀ a b : Fin 6, ∀ X : Matrix (Fin 2) (Fin 2) F2,
      X ≠ 0 → sqSymp a * X * sqSymp b ≠ 0 := by
    intro a b X hX h0
    obtain ⟨a', ha'⟩ := exists_sqSymp_inv a
    obtain ⟨b', hb'⟩ := exists_sqSymp_inv b
    have hb'' : sqSymp b * sqSymp b' = 1 := mul_eq_one_comm.mp hb'
    have hX0 : X = 0 := by
      calc X = sqSymp a' * (sqSymp a * X * sqSymp b) * sqSymp b' := by
            simp only [Matrix.mul_assoc, hb'', Matrix.mul_one]
            rw [← Matrix.mul_assoc (sqSymp a'), ha', Matrix.one_mul]
        _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
    exact hX hX0
  have h1 := block_ofBlocks (sqSymp l₀) 0 0 (sqSymp l₁)
  have hc := block_ofBlocks (1 : Matrix (Fin 2) (Fin 2) F2) E11 E00 1
  have h3 := block_ofBlocks (sqSymp r₀) 0 0 (sqSymp r₁)
  rintro (⟨h01, -⟩ | ⟨h00, -⟩)
  · rw [block_mul, block_mul, block_mul] at h01
    simp only [localSymp, sympCNOT, h1.1, h1.2.1, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2,
      h3.2.1, h3.2.2.2, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at h01
    exact hne l₀ r₁ E11 (by decide) h01
  · rw [block_mul, block_mul, block_mul] at h00
    simp only [localSymp, sympCNOT, h1.1, h1.2.1, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2,
      h3.1, h3.2.2.1, Matrix.mul_zero, Matrix.zero_mul, add_zero] at h00
    exact hne l₀ r₀ 1 (by decide) h00

theorem not_isNonEntanglingSymp_swap_cnot (l₀ l₁ r₀ r₁ : Fin 6) :
    ¬ isNonEntanglingSymp (localSymp l₀ l₁ * (sympSWAP * sympCNOT) * localSymp r₀ r₁) := by
  have hcomm : localSymp l₀ l₁ * (sympSWAP * sympCNOT) * localSymp r₀ r₁ =
      sympSWAP * (localSymp l₁ l₀ * sympCNOT * localSymp r₀ r₁) := by
    have hS : localSymp l₀ l₁ * sympSWAP = sympSWAP * localSymp l₁ l₀ := by
      apply block_ext; intro p q
      rw [block_mul, block_mul]
      have hs := block_ofBlocks (0 : Matrix (Fin 2) (Fin 2) F2) 1 1 0
      have h1 := block_ofBlocks (sqSymp l₀) 0 0 (sqSymp l₁)
      have h2 := block_ofBlocks (sqSymp l₁) 0 0 (sqSymp l₀)
      fin_cases p <;> fin_cases q <;>
        simp [sympSWAP, localSymp, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2,
          h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2]
    calc localSymp l₀ l₁ * (sympSWAP * sympCNOT) * localSymp r₀ r₁
        = (localSymp l₀ l₁ * sympSWAP) * sympCNOT * localSymp r₀ r₁ := by
            simp only [Matrix.mul_assoc]
      _ = sympSWAP * (localSymp l₁ l₀ * sympCNOT * localSymp r₀ r₁) := by
            rw [hS]; simp only [Matrix.mul_assoc]
  rw [hcomm]
  intro h
  apply not_isNonEntanglingSymp_cnot l₁ l₀ r₀ r₁
  have hs := block_ofBlocks (0 : Matrix (Fin 2) (Fin 2) F2) 1 1 0
  have hsw : ∀ X : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F2,
      block (sympSWAP * X) 0 0 = block X 1 0 ∧
      block (sympSWAP * X) 0 1 = block X 1 1 ∧
      block (sympSWAP * X) 1 0 = block X 0 0 ∧
      block (sympSWAP * X) 1 1 = block X 0 1 := fun X => by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [block_mul]; simp [sympSWAP, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2])
  rcases h with ⟨h01, h10⟩ | ⟨h00, h11⟩
  · right; exact ⟨(hsw _).2.2.1 ▸ h10, (hsw _).2.1 ▸ h01⟩
  · left; exact ⟨(hsw _).2.2.2 ▸ h11, (hsw _).1 ▸ h00⟩

/-! ### Lifting `Sp(4, F₂)` double cosets to `Clifford (Fin 2)` -/

/-- The six single-qubit Clifford matrices realizing `sqSymp`. -/
noncomputable def sqUnit : Fin 6 → Matrix F2 F2 ℂ :=
  ![1, Qubit.hadamard, Qubit.rot (Real.pi / 4),
    Qubit.hadamard * Qubit.rot (Real.pi / 4),
    Qubit.rot (Real.pi / 4) * Qubit.hadamard,
    Qubit.hadamard * Qubit.rot (Real.pi / 4) * Qubit.hadamard]

theorem hadamardClif (j : Fin 2) :
    ∃ U : Clifford (Fin 2),
      ((U : Matrix.unitaryGroup Q2 ℂ) : Matrix Q2 Q2 ℂ) = hadamard j ∧
      (toSymplectic U : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F2) =
        if j = 0 then ofBlocks h2 0 0 1 else ofBlocks 1 0 0 h2 := by
  obtain ⟨hC, hconj⟩ := exists_conjAut_eq_of_forall_mul_eq (hadamard_mem_unitaryGroup j)
    (PauliAut.hadamard j) (hadamard_mul_toMatrix j)
  refine ⟨⟨⟨hadamard j, hadamard_mem_unitaryGroup j⟩, hC⟩, rfl, ?_⟩
  change (conjAut _).symplecticMatrix = _
  rw [hconj]
  fin_cases j <;> decide +kernel

theorem phaseClif (j : Fin 2) :
    ∃ U : Clifford (Fin 2),
      ((U : Matrix.unitaryGroup Q2 ℂ) : Matrix Q2 Q2 ℂ) = phaseGate j ∧
      (toSymplectic U : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F2) =
        if j = 0 then ofBlocks s2 0 0 1 else ofBlocks 1 0 0 s2 := by
  have hmem : phaseGate j ∈ Matrix.unitaryGroup Q2 ℂ := rot_mem_unitaryGroup _ j
  obtain ⟨hC, hconj⟩ := exists_conjAut_eq_of_forall_mul_eq hmem
    (PauliAut.phaseGate j) (phaseGate_mul_toMatrix j)
  refine ⟨⟨⟨phaseGate j, hmem⟩, hC⟩, rfl, ?_⟩
  change (conjAut _).symplecticMatrix = _
  rw [hconj]
  fin_cases j <;> decide +kernel

theorem cnotClif :
    ∃ U : Clifford (Fin 2),
      ((U : Matrix.unitaryGroup Q2 ℂ) : Matrix Q2 Q2 ℂ) = cnot (0 : Fin 2) 1 ∧
      (toSymplectic U : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F2) = sympCNOT := by
  obtain ⟨hC, hconj⟩ := exists_conjAut_eq_of_forall_mul_eq
    (cnot_mem_unitaryGroup (by decide : (0 : Fin 2) ≠ 1))
    (PauliAut.cnot 0 1 (by decide)) (cnot_mul_toMatrix 0 1 (by decide))
  refine ⟨⟨⟨cnot 0 1, cnot_mem_unitaryGroup (by decide)⟩, hC⟩, rfl, ?_⟩
  change (conjAut _).symplecticMatrix = _
  rw [hconj]
  decide +kernel

theorem swapClif :
    ∃ U : Clifford (Fin 2),
      ((U : Matrix.unitaryGroup Q2 ℂ) : Matrix Q2 Q2 ℂ) = swap (0 : Fin 2) 1 ∧
      (toSymplectic U : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F2) = sympSWAP := by
  obtain ⟨U01, hU01m, hU01s⟩ := cnotClif
  obtain ⟨hC10, hconj10⟩ := exists_conjAut_eq_of_forall_mul_eq
    (cnot_mem_unitaryGroup (by decide : (1 : Fin 2) ≠ 0))
    (PauliAut.cnot 1 0 (by decide)) (cnot_mul_toMatrix 1 0 (by decide))
  let U10 : Clifford (Fin 2) := ⟨⟨cnot 1 0, cnot_mem_unitaryGroup (by decide)⟩, hC10⟩
  have hU10s : (toSymplectic U10 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F2) =
      ofBlocks 1 E00 E11 1 := by
    change (conjAut U10).symplecticMatrix = _
    rw [hconj10]
    decide +kernel
  refine ⟨U01 * U10 * U01, ?_, ?_⟩
  · change ((U01 : Matrix.unitaryGroup Q2 ℂ) : Matrix Q2 Q2 ℂ) * cnot 1 0 *
      ((U01 : Matrix.unitaryGroup Q2 ℂ) : Matrix Q2 Q2 ℂ) = swap 0 1
    rw [hU01m, swap_eq 0 1 (by decide)]
  · simp only [map_mul, Submonoid.coe_mul, hU01s, hU10s]
    decide +kernel

theorem localClif (k₀ k₁ : Fin 6) :
    ∃ U : Clifford (Fin 2),
      ((U : Matrix.unitaryGroup Q2 ℂ) : Matrix Q2 Q2 ℂ) = Matrix.piKron ![sqUnit k₀, sqUnit k₁] ∧
      (toSymplectic U : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F2) = localSymp k₀ k₁ := by
  obtain ⟨H0, hH0m, hH0s⟩ := hadamardClif 0
  obtain ⟨H1, hH1m, hH1s⟩ := hadamardClif 1
  obtain ⟨S0, hS0m, hS0s⟩ := phaseClif 0
  obtain ⟨S1, hS1m, hS1s⟩ := phaseClif 1
  have hsite : ∀ (j : Fin 2) (k : Fin 6),
      ∃ U : Clifford (Fin 2),
        ((U : Matrix.unitaryGroup Q2 ℂ) : Matrix Q2 Q2 ℂ) = Qubit.onSite j (sqUnit k) ∧
        (toSymplectic U : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F2) =
          if j = 0 then ofBlocks (sqSymp k) 0 0 1 else ofBlocks 1 0 0 (sqSymp k) := by
    intro j k
    have h1 : (ofBlocks (1 : Matrix (Fin 2) (Fin 2) F2) 0 0 1) = 1 := by decide
    fin_cases j
    · fin_cases k
      · exact ⟨1, by simp [sqUnit], by simp [sqSymp, h1]⟩
      · exact ⟨H0, hH0m, by simpa [sqSymp] using hH0s⟩
      · exact ⟨S0, hS0m, by simpa [sqSymp] using hS0s⟩
      · refine ⟨H0 * S0, ?_, ?_⟩
        · change _ * _ = _; rw [hH0m, hS0m, hadamard, phaseGate, rot, Qubit.onSite_mul]; rfl
        · simp only [map_mul, Submonoid.coe_mul, hH0s, hS0s, ↓reduceIte, sqSymp]; decide
      · refine ⟨S0 * H0, ?_, ?_⟩
        · change _ * _ = _; rw [hS0m, hH0m, hadamard, phaseGate, rot, Qubit.onSite_mul]; rfl
        · simp only [map_mul, Submonoid.coe_mul, hS0s, hH0s, ↓reduceIte, sqSymp]; decide
      · refine ⟨H0 * S0 * H0, ?_, ?_⟩
        · change _ * _ * _ = _
          rw [hH0m, hS0m, hadamard, phaseGate, rot, Qubit.onSite_mul, Qubit.onSite_mul]; rfl
        · simp only [map_mul, Submonoid.coe_mul, hH0s, hS0s, ↓reduceIte, sqSymp]; decide
    · fin_cases k
      · exact ⟨1, by simp [sqUnit], by simp [sqSymp, h1]⟩
      · exact ⟨H1, hH1m, by simpa [sqSymp] using hH1s⟩
      · exact ⟨S1, hS1m, by simpa [sqSymp] using hS1s⟩
      · refine ⟨H1 * S1, ?_, ?_⟩
        · change _ * _ = _; rw [hH1m, hS1m, hadamard, phaseGate, rot, Qubit.onSite_mul]; rfl
        · simp only [map_mul, Submonoid.coe_mul, hH1s, hS1s, show (1 : Fin 2) ≠ 0 by decide,
            ↓reduceIte, sqSymp]; decide
      · refine ⟨S1 * H1, ?_, ?_⟩
        · change _ * _ = _; rw [hS1m, hH1m, hadamard, phaseGate, rot, Qubit.onSite_mul]; rfl
        · simp only [map_mul, Submonoid.coe_mul, hS1s, hH1s, show (1 : Fin 2) ≠ 0 by decide,
            ↓reduceIte, sqSymp]; decide
      · refine ⟨H1 * S1 * H1, ?_, ?_⟩
        · change _ * _ * _ = _
          rw [hH1m, hS1m, hadamard, phaseGate, rot, Qubit.onSite_mul, Qubit.onSite_mul]; rfl
        · simp only [map_mul, Submonoid.coe_mul, hH1s, hS1s, show (1 : Fin 2) ≠ 0 by decide,
            ↓reduceIte, sqSymp]; decide
  obtain ⟨U0, hU0m, hU0s⟩ := hsite 0 k₀
  obtain ⟨U1, hU1m, hU1s⟩ := hsite 1 k₁
  refine ⟨U0 * U1, ?_, ?_⟩
  · change ((U0 : Matrix.unitaryGroup Q2 ℂ) : Matrix Q2 Q2 ℂ) *
      ((U1 : Matrix.unitaryGroup Q2 ℂ) : Matrix Q2 Q2 ℂ) = Matrix.piKron ![sqUnit k₀, sqUnit k₁]
    rw [hU0m, hU1m, Qubit.onSite, Qubit.onSite, Matrix.piKron_mul]
    congr 1; funext i; fin_cases i <;> simp
  · simp only [map_mul, Submonoid.coe_mul, hU0s, hU1s, ↓reduceIte,
      show (1 : Fin 2) ≠ 0 by decide]
    apply block_ext; intro p q
    rw [block_mul]
    have h0 := block_ofBlocks (sqSymp k₀) 0 0 1
    have h1 := block_ofBlocks 1 0 0 (sqSymp k₁)
    have h2 := block_ofBlocks (sqSymp k₀) 0 0 (sqSymp k₁)
    fin_cases p <;> fin_cases q <;>
      simp [localSymp, h0.1, h0.2.1, h0.2.2.1, h0.2.2.2,
        h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2]

theorem sqUnit_mem_unitaryGroup (k : Fin 6) : sqUnit k ∈ Matrix.unitaryGroup F2 ℂ := by
  obtain ⟨U, hUm, -⟩ := localClif k 0
  have h1 : (U : Matrix.unitaryGroup Q2 ℂ).valᴴ * (U : Matrix.unitaryGroup Q2 ℂ).val = 1 :=
    conjTranspose_mul_self _
  rw [hUm, Matrix.piKron_conjTranspose, Matrix.piKron_mul] at h1
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext a b
  have h00 := congrFun (congrFun h1 ![a, 0]) ![b, 0]
  simp only [Matrix.piKron_apply, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    show sqUnit 0 = 1 from rfl, conjTranspose_one, Matrix.mul_one, Matrix.one_apply] at h00
  have hiff : (![a, 0] : Q2) = ![b, 0] ↔ a = b :=
    ⟨fun h => congrFun h 0, fun h => by rw [h]⟩
  rw [Matrix.one_apply]
  simpa [hiff] using h00

/-- Single-qubit Pauli matrix `X^x Z^z`. -/
def sqPauli (x z : F2) : Matrix F2 F2 ℂ :=
  Matrix.of fun a b => if a = b + x then (-1 : ℂ) ^ (z * b).val else 0

theorem sqPauli_mem_unitaryGroup (x z : F2) : sqPauli x z ∈ Matrix.unitaryGroup F2 ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext a b
  rw [Matrix.mul_apply, F2.sum_eq]
  rcases F2.eq_zero_or_eq_one x with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one z with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [sqPauli, conjTranspose_apply, show (1 : F2).val = 1 from rfl,
      show (1 : F2) + 1 = 0 by decide]

/-- Every two-qubit Pauli matrix factors as a phase times a tensor product of single-qubit
unitaries. -/
theorem toMatrix_eq_smul_piKron (Q : Pauli (Fin 2)) :
    Pauli.toMatrix Q =
      Complex.I ^ Q.phase.val •
        Matrix.piKron ![sqPauli (Q.x 0) (Q.z 0), sqPauli (Q.x 1) (Q.z 1)] := by
  have hpow : ∀ a b : F2, (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
    intro a b
    rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
      simp [show (1 : F2).val = 1 from rfl, show (1 : F2) + 1 = 0 by decide]
  ext t s
  simp only [Pauli.toMatrix_apply, Matrix.smul_apply, Matrix.piKron_apply, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, sqPauli, Matrix.of_apply, smul_eq_mul]
  have hiff : t = s + Q.x ↔ t 0 = s 0 + Q.x 0 ∧ t 1 = s 1 + Q.x 1 := by
    constructor
    · intro h; exact ⟨congrFun h 0, congrFun h 1⟩
    · rintro ⟨h0, h1⟩; funext i; fin_cases i <;> simp [h0, h1]
  have hdot : Q.z ⬝ᵥ s = Q.z 0 * s 0 + Q.z 1 * s 1 := by
    simp [dotProduct, Fin.sum_univ_two]
  simp only [hiff, hdot, hpow]
  by_cases h0 : t 0 = s 0 + Q.x 0 <;> by_cases h1 : t 1 = s 1 + Q.x 1 <;>
    simp [h0, h1]

/-- **Complete two-qubit Clifford decomposition**: every `U : Clifford (Fin 2)` factors as
`(L₀ ⊗ L₁) * V * (R₀ ⊗ R₁)` for single-qubit unitaries `L₀, L₁, R₀, R₁` and
`V ∈ {1, swap 0 1, cnot 0 1, swap 0 1 * cnot 0 1}`, with `V ∈ {1, swap 0 1}` when
`isNonEntanglingSymp (toSymplectic U)` and `V ∈ {cnot 0 1, swap 0 1 * cnot 0 1}` otherwise. -/
theorem clifford_fin2_decomp (U : Clifford (Fin 2)) :
    ∃ (L₀ L₁ R₀ R₁ : Matrix F2 F2 ℂ),
      L₀ ∈ Matrix.unitaryGroup F2 ℂ ∧ L₁ ∈ Matrix.unitaryGroup F2 ℂ ∧
      R₀ ∈ Matrix.unitaryGroup F2 ℂ ∧ R₁ ∈ Matrix.unitaryGroup F2 ℂ ∧
      ((isNonEntanglingSymp (toSymplectic U) ∧
          (((U : Matrix.unitaryGroup Q2 ℂ) : Matrix Q2 Q2 ℂ) =
              Matrix.piKron ![L₀, L₁] * 1 * Matrix.piKron ![R₀, R₁] ∨
            ((U : Matrix.unitaryGroup Q2 ℂ) : Matrix Q2 Q2 ℂ) =
              Matrix.piKron ![L₀, L₁] * swap 0 1 * Matrix.piKron ![R₀, R₁])) ∨
        (¬ isNonEntanglingSymp (toSymplectic U) ∧
          (((U : Matrix.unitaryGroup Q2 ℂ) : Matrix Q2 Q2 ℂ) =
              Matrix.piKron ![L₀, L₁] * cnot 0 1 * Matrix.piKron ![R₀, R₁] ∨
            ((U : Matrix.unitaryGroup Q2 ℂ) : Matrix Q2 Q2 ℂ) =
              Matrix.piKron ![L₀, L₁] * (swap 0 1 * cnot 0 1) * Matrix.piKron ![R₀, R₁]))) := by
  have hlift : ∀ (l₀ l₁ r₀ r₁ : Fin 6) (VC : Clifford (Fin 2)) (V : Matrix Q2 Q2 ℂ),
      ((VC : Matrix.unitaryGroup Q2 ℂ) : Matrix Q2 Q2 ℂ) = V →
      (toSymplectic U : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F2) =
        localSymp l₀ l₁ * (toSymplectic VC : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F2) *
          localSymp r₀ r₁ →
      ∃ L₀ L₁ R₀ R₁ : Matrix F2 F2 ℂ,
        L₀ ∈ Matrix.unitaryGroup F2 ℂ ∧ L₁ ∈ Matrix.unitaryGroup F2 ℂ ∧
        R₀ ∈ Matrix.unitaryGroup F2 ℂ ∧ R₁ ∈ Matrix.unitaryGroup F2 ℂ ∧
        ((U : Matrix.unitaryGroup Q2 ℂ) : Matrix Q2 Q2 ℂ) =
          Matrix.piKron ![L₀, L₁] * V * Matrix.piKron ![R₀, R₁] := by
    intro l₀ l₁ r₀ r₁ VC V hVm hsymp
    obtain ⟨LC, hLm, hLs⟩ := localClif l₀ l₁
    obtain ⟨RC, hRm, hRs⟩ := localClif r₀ r₁
    have hker : U * (LC * VC * RC)⁻¹ ∈ (toSymplectic (ι := Fin 2)).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
      apply Subtype.ext
      simp only [map_mul, Submonoid.coe_mul, hLs, hRs]
      exact hsymp
    obtain ⟨c, Q, hQ⟩ := mem_ker_toSymplectic.mp hker
    have hUeq : ((U : Matrix.unitaryGroup Q2 ℂ) : Matrix Q2 Q2 ℂ) =
        c • Pauli.toMatrix Q * (Matrix.piKron ![sqUnit l₀, sqUnit l₁] * V *
          Matrix.piKron ![sqUnit r₀, sqUnit r₁]) := by
      have hprod : U = (U * (LC * VC * RC)⁻¹) * (LC * VC * RC) := by
        rw [mul_assoc, inv_mul_cancel, mul_one]
      have hmat := congrArg (fun W : Clifford (Fin 2) =>
        ((W : Matrix.unitaryGroup Q2 ℂ) : Matrix Q2 Q2 ℂ)) hprod
      change ((U : Matrix.unitaryGroup Q2 ℂ) : Matrix Q2 Q2 ℂ) =
        (((U * (LC * VC * RC)⁻¹ : Clifford (Fin 2)) : Matrix.unitaryGroup Q2 ℂ) : Matrix Q2 Q2 ℂ) *
          (((LC : Matrix.unitaryGroup Q2 ℂ) : Matrix Q2 Q2 ℂ) *
            ((VC : Matrix.unitaryGroup Q2 ℂ) : Matrix Q2 Q2 ℂ) *
            ((RC : Matrix.unitaryGroup Q2 ℂ) : Matrix Q2 Q2 ℂ)) at hmat
      rw [hQ, hLm, hVm, hRm] at hmat
      exact hmat
    have hc_unit : star c * c = 1 := by
      have hmem : (c • Pauli.toMatrix Q) ∈ Matrix.unitaryGroup Q2 ℂ := by
        rw [← hQ]
        exact ((U * (LC * VC * RC)⁻¹ : Clifford (Fin 2)) : Matrix.unitaryGroup Q2 ℂ).property
      have h1 := (Matrix.mem_unitaryGroup_iff').mp hmem
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, Pauli.conjTranspose_toMatrix, ← map_mul,
        inv_mul_cancel, map_one] at h1
      simpa using congrFun (congrFun h1 0) 0
    have hI_unit : star (Complex.I ^ Q.phase.val) * (Complex.I ^ Q.phase.val) = 1 := by
      rw [star_pow, Complex.star_def, Complex.conj_I, ← mul_pow, neg_mul, Complex.I_mul_I,
        neg_neg, one_pow]
    let α := c * Complex.I ^ Q.phase.val
    have hα : star α * α = 1 := by
      simp only [α, star_mul']
      calc star c * star (Complex.I ^ Q.phase.val) * (c * Complex.I ^ Q.phase.val)
          = (star c * c) * (star (Complex.I ^ Q.phase.val) * Complex.I ^ Q.phase.val) := by ring
        _ = 1 := by rw [hc_unit, hI_unit, mul_one]
    let L₀ := α • sqPauli (Q.x 0) (Q.z 0) * sqUnit l₀
    let L₁ := sqPauli (Q.x 1) (Q.z 1) * sqUnit l₁
    have hL₀ : L₀ ∈ Matrix.unitaryGroup F2 ℂ := by
      refine mul_mem ?_ (sqUnit_mem_unitaryGroup l₀)
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, hα, one_smul]
      exact (Matrix.mem_unitaryGroup_iff').mp (sqPauli_mem_unitaryGroup _ _)
    have hL₁ : L₁ ∈ Matrix.unitaryGroup F2 ℂ :=
      mul_mem (sqPauli_mem_unitaryGroup _ _) (sqUnit_mem_unitaryGroup l₁)
    refine ⟨L₀, L₁, sqUnit r₀, sqUnit r₁, hL₀, hL₁,
      sqUnit_mem_unitaryGroup r₀, sqUnit_mem_unitaryGroup r₁, ?_⟩
    rw [hUeq, toMatrix_eq_smul_piKron, smul_smul]
    have hpiL : Matrix.piKron ![L₀, L₁] =
        α • Matrix.piKron ![sqPauli (Q.x 0) (Q.z 0), sqPauli (Q.x 1) (Q.z 1)] *
          Matrix.piKron ![sqUnit l₀, sqUnit l₁] := by
      rw [Matrix.smul_mul, Matrix.piKron_mul]
      ext a b
      simp only [Matrix.smul_apply, Matrix.piKron_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, L₀, L₁, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, mul_assoc]
    rw [hpiL]
    simp only [Matrix.mul_assoc]; rfl
  obtain ⟨CN, hCNm, hCNs⟩ := cnotClif
  obtain ⟨SW, hSWm, hSWs⟩ := swapClif
  obtain ⟨l₀, l₁, r₀, r₁, hdec | hdec | hdec | hdec⟩ := symplectic_fin2_decomp (toSymplectic U)
  · obtain ⟨L₀, L₁, R₀, R₁, hL₀, hL₁, hR₀, hR₁, hU⟩ :=
      hlift l₀ l₁ r₀ r₁ 1 1 rfl (by simpa using hdec)
    exact ⟨L₀, L₁, R₀, R₁, hL₀, hL₁, hR₀, hR₁,
      Or.inl ⟨hdec.symm ▸ isNonEntanglingSymp_local l₀ l₁ r₀ r₁, Or.inl hU⟩⟩
  · obtain ⟨L₀, L₁, R₀, R₁, hL₀, hL₁, hR₀, hR₁, hU⟩ :=
      hlift l₀ l₁ r₀ r₁ SW (swap 0 1) hSWm (by simpa [hSWs] using hdec)
    exact ⟨L₀, L₁, R₀, R₁, hL₀, hL₁, hR₀, hR₁,
      Or.inl ⟨hdec.symm ▸ isNonEntanglingSymp_swap l₀ l₁ r₀ r₁, Or.inr hU⟩⟩
  · obtain ⟨L₀, L₁, R₀, R₁, hL₀, hL₁, hR₀, hR₁, hU⟩ :=
      hlift l₀ l₁ r₀ r₁ CN (cnot 0 1) hCNm (by simpa [hCNs] using hdec)
    exact ⟨L₀, L₁, R₀, R₁, hL₀, hL₁, hR₀, hR₁,
      Or.inr ⟨hdec.symm ▸ not_isNonEntanglingSymp_cnot l₀ l₁ r₀ r₁, Or.inl hU⟩⟩
  · obtain ⟨L₀, L₁, R₀, R₁, hL₀, hL₁, hR₀, hR₁, hU⟩ :=
      hlift l₀ l₁ r₀ r₁ (SW * CN) (swap 0 1 * cnot 0 1)
        (by change _ * _ = _; rw [hSWm, hCNm])
        (by simpa [map_mul, Submonoid.coe_mul, hSWs, hCNs] using hdec)
    exact ⟨L₀, L₁, R₀, R₁, hL₀, hL₁, hR₀, hR₁,
      Or.inr ⟨hdec.symm ▸ not_isNonEntanglingSymp_swap_cnot l₀ l₁ r₀ r₁, Or.inr hU⟩⟩

/-! ### Complete bi-entangling classification for every two-qubit Clifford gate -/

/-- **Non-entangling two-qubit Clifford gates are bi-entangling for every noise level
`p ∈ [0, 1]`.** -/
theorem noisyChoiOf_mem_biEnt_of_nonEntangling (U : Clifford (Fin 2))
    (hne : isNonEntanglingSymp (toSymplectic U)) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    noisyChoiOf ((U : Matrix.unitaryGroup Q2 ℂ) : Matrix Q2 Q2 ℂ) p ∈ BiEnt := by
  obtain ⟨L₀, L₁, R₀, R₁, hL₀, hL₁, hR₀, hR₁, ⟨-, h1 | hS⟩ | ⟨hnot, -⟩⟩ :=
    clifford_fin2_decomp U
  · rw [h1, noisyChoiOf_local_mem_biEnt_iff hL₀ hL₁ hR₀ hR₁]
    exact noisyChoiOf_one_mem_biEnt hp0 hp1
  · rw [hS, noisyChoiOf_local_mem_biEnt_iff hL₀ hL₁ hR₀ hR₁]
    exact noisyChoiOf_swap_mem_biEnt hp0 hp1
  · exact absurd hne hnot

/-- **Every entangling two-qubit Clifford gate has exact bi-entangling threshold `(8 - 2√6)/5`**
for all `p ≤ 1` under independent single-qubit depolarizing noise `(D_p ⊗ D_p) ∘ U`
(generalizing `Clifford.BiEntanglingCNOT.noisyChoi_mem_biEnt_iff` and Virmani–Huelga–Plenio,
arXiv:quant-ph/0408076, Section III (c), from `CNOT` to every entangling two-qubit Clifford). -/
theorem noisyChoiOf_mem_biEnt_iff_of_entangling (U : Clifford (Fin 2))
    (hent : ¬ isNonEntanglingSymp (toSymplectic U)) {p : ℝ} (hp1 : p ≤ 1) :
    noisyChoiOf ((U : Matrix.unitaryGroup Q2 ℂ) : Matrix Q2 Q2 ℂ) p ∈ BiEnt ↔
      (8 - 2 * Real.sqrt 6) / 5 ≤ p := by
  obtain ⟨L₀, L₁, R₀, R₁, hL₀, hL₁, hR₀, hR₁, ⟨hne, -⟩ | ⟨-, hC | hSC⟩⟩ :=
    clifford_fin2_decomp U
  · exact absurd hne hent
  · rw [hC, noisyChoiOf_local_mem_biEnt_iff hL₀ hL₁ hR₀ hR₁, noisyChoiOf_cnot]
    exact noisyChoi_mem_biEnt_iff hp1
  · rw [hSC, noisyChoiOf_local_mem_biEnt_iff hL₀ hL₁ hR₀ hR₁]
    exact noisyChoiOf_swap_cnot_mem_biEnt_iff hp1

/-- **Complete bi-entangling dichotomy for two-qubit Clifford gates**: every `U : Clifford (Fin 2)`
is either bi-entangling for all `p ∈ [0, 1]` (threshold `0`, non-entangling Cliffords), or has
exact bi-entangling threshold `(8 - 2√6)/5` for all `p ≤ 1` (all entangling Cliffords). -/
theorem noisyChoiOf_clifford_dichotomy (U : Clifford (Fin 2)) :
    (∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      noisyChoiOf ((U : Matrix.unitaryGroup Q2 ℂ) : Matrix Q2 Q2 ℂ) p ∈ BiEnt) ∨
    (∀ p : ℝ, p ≤ 1 →
      (noisyChoiOf ((U : Matrix.unitaryGroup Q2 ℂ) : Matrix Q2 Q2 ℂ) p ∈ BiEnt ↔
        (8 - 2 * Real.sqrt 6) / 5 ≤ p)) := by
  by_cases hne : isNonEntanglingSymp (toSymplectic U)
  · exact Or.inl fun p hp0 hp1 => noisyChoiOf_mem_biEnt_of_nonEntangling U hne hp0 hp1
  · exact Or.inr fun p hp1 => noisyChoiOf_mem_biEnt_iff_of_entangling U hne hp1

/-- **Exact bi-entangling threshold for reversed `CNOT` (`cnot 1 0`)**: `(8 - 2√6)/5`. -/
theorem noisyChoiOf_cnot10_mem_biEnt_iff {p : ℝ} (hp1 : p ≤ 1) :
    noisyChoiOf (cnot (1 : Fin 2) 0) p ∈ BiEnt ↔ (8 - 2 * Real.sqrt 6) / 5 ≤ p := by
  obtain ⟨hC10, hconj10⟩ := exists_conjAut_eq_of_forall_mul_eq
    (cnot_mem_unitaryGroup (by decide : (1 : Fin 2) ≠ 0))
    (PauliAut.cnot 1 0 (by decide)) (cnot_mul_toMatrix 1 0 (by decide))
  let U : Clifford (Fin 2) := ⟨⟨cnot 1 0, cnot_mem_unitaryGroup (by decide)⟩, hC10⟩
  have hsymp : (toSymplectic U : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F2) =
      ofBlocks 1 E00 E11 1 := by
    change (conjAut U).symplecticMatrix = _
    rw [hconj10]
    decide +kernel
  have hent : ¬ isNonEntanglingSymp (toSymplectic U) := by
    unfold isNonEntanglingSymp
    rw [hsymp]
    rintro (⟨h01, -⟩ | ⟨h00, -⟩) <;>
      have hb := block_ofBlocks (1 : Matrix (Fin 2) (Fin 2) F2) E00 E11 1
    · rw [hb.2.1] at h01; exact absurd h01 (by decide)
    · rw [hb.1] at h00; exact absurd h00 (by decide)
  exact noisyChoiOf_mem_biEnt_iff_of_entangling U hent hp1

end BiEntanglingClifford

end Clifford
