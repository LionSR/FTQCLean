/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Bounds.CodeCounting
import FTQCLean.Stabilizer.Bounds.RandomCodes

/-!
# A random stabilizer code has no generators on nearby qubits

The introduction to topological codes remarks that the generators of a stabilizer code chosen at
random are unlikely to act only on qubits that are near each other. This file proves it by
counting. By the symmetry of the symplectic space every nontrivial class of Pauli operators lies in
the stabilizer of the same number of `[[n, k]]` codes, so that the fraction of these codes whose
stabilizer contains a given nontrivial class is `(2 ^ (n - k) - 1) / (4 ^ n - 1) ≤ 2 ^ (-(n + k))`.

"Near each other" is a finite family `𝓡` of allowed sets of qubits (the balls of some radius in a
two- or three-dimensional arrangement, say). A code with at least one stabilizer generator all of
whose generators are supported in sets of `𝓡` contains a nontrivial class supported in a set of
`𝓡`, so the fraction of such codes is at most `∑_{A ∈ 𝓡} 4 ^ |A| / 2 ^ (n + k)`. For `R` allowed
sets of at most `b` qubits this is `R 4 ^ b / 2 ^ (n + k)`, exponentially small in `n` whenever `R`
is polynomial in `n` and `b` is fixed.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
introduction to Chapter 17.

## Main definitions

* `StabCode.HasGeneratorsIn`

## Main statements

* `LinearMap.BilinForm.card_sub_one_mul_card_mem`
* `StabCode.card_sub_one_mul_card_mem_hat`
* `StabCode.card_mem_hat_div_le`
* `StabCode.card_hasGeneratorsIn_div_le`
-/

open Finset Module

namespace LinearMap.BilinForm

variable {K V : Type*} [Field K] [Finite K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {B : LinearMap.BilinForm K V}

omit [Finite K] in
/-- The number of isotropic subspaces of dimension `k` that contain `u` is the same for all
nonzero vectors `u`. -/
theorem card_isotropic_mem_eq (hB : B.Nondegenerate) (hA : B.IsAlt) {u v : V} (hu : u ≠ 0)
    (hv : v ≠ 0) (k : ℕ) :
    Nat.card {W : Submodule K V // B.IsTotallyIsotropic W ∧ finrank K W = k ∧ u ∈ W} =
      Nat.card {W : Submodule K V // B.IsTotallyIsotropic W ∧ finrank K W = k ∧ v ∈ W} := by
  obtain ⟨f, hf, rfl⟩ := exists_isometry_apply_eq hB hA hu hv
  have hfin : ∀ W : Submodule K V,
      finrank K ((Submodule.orderIsoMapComap f) W) = finrank K W := fun W ↦
    LinearEquiv.finrank_map_eq f W
  refine Nat.card_congr (Equiv.subtypeEquiv (Submodule.orderIsoMapComap f).toEquiv fun W ↦ ?_)
  simp only [RelIso.coe_fn_toEquiv, Submodule.orderIsoMapComap_apply,
    isTotallyIsotropic_map_iff hf, hfin, mem_map_equiv_apply_iff]

/-- Double counting of the pairs `(W, u)` of an isotropic subspace `W` of dimension `k` and a
nonzero vector `u ∈ W`: with `C` the number of such `W` for a fixed nonzero `u`,
`(q ^ N - 1) C = I_k (q ^ k - 1)`. -/
theorem card_sub_one_mul_card_mem (hB : B.Nondegenerate) (hA : B.IsAlt) {v : V} (hv : v ≠ 0)
    (k : ℕ) :
    (Nat.card K ^ finrank K V - 1) *
        Nat.card {W : Submodule K V // B.IsTotallyIsotropic W ∧ finrank K W = k ∧ v ∈ W} =
      Nat.card {W : Submodule K V // B.IsTotallyIsotropic W ∧ finrank K W = k} *
        (Nat.card K ^ k - 1) := by
  classical
  have : Finite V := Module.finite_of_finite K
  have : Finite (Submodule K V) := Finite.of_injective _ SetLike.coe_injective
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype (Submodule K V) := Fintype.ofFinite _
  let R : Submodule K V → V → Prop := fun W u ↦
    (B.IsTotallyIsotropic W ∧ finrank K W = k) ∧ (u ≠ 0 ∧ u ∈ W)
  have hsum := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (univ : Finset (Submodule K V))) (t := (univ : Finset V)) (r := R)
  have hleft : ∀ W : Submodule K V, #((univ : Finset V).bipartiteAbove R W) =
      if B.IsTotallyIsotropic W ∧ finrank K W = k then Nat.card K ^ k - 1 else 0 := by
    intro W
    split_ifs with hW
    · have h1 : (univ : Finset V).bipartiteAbove R W = (univ.filter fun u ↦ u ∈ W).erase 0 := by
        ext u
        simp [bipartiteAbove, R, hW]
      have h2 : #(univ.filter fun u ↦ u ∈ W) = Nat.card K ^ k := by
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← hW.2]
        exact Module.natCard_eq_pow_finrank
      rw [h1, card_erase_of_mem (by simp), h2]
    · simp [bipartiteAbove, R, hW]
  have hright : ∀ u : V, #((univ : Finset (Submodule K V)).bipartiteBelow R u) =
      if u = 0 then 0 else Nat.card {W : Submodule K V //
        B.IsTotallyIsotropic W ∧ finrank K W = k ∧ v ∈ W} := by
    intro u
    split_ifs with hu
    · subst hu
      simp [bipartiteBelow, R]
    · rw [← card_isotropic_mem_eq hB hA hu hv k, Nat.card_eq_fintype_card,
        Fintype.card_subtype, bipartiteBelow]
      congr 1
      ext W
      simp [R, hu, and_assoc]
  rw [sum_congr rfl fun W _ ↦ hleft W, sum_congr rfl fun u _ ↦ hright u, sum_ite, sum_ite,
    sum_const_zero, sum_const_zero, add_zero, zero_add, sum_const, sum_const, smul_eq_mul,
    smul_eq_mul, filter_ne', card_erase_of_mem (mem_univ _), card_univ,
    ← Nat.card_eq_fintype_card, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card] at hsum
  rw [← Module.natCard_eq_pow_finrank (K := K) (V := V), ← hsum]

end LinearMap.BilinForm

namespace StabCode

variable {ι : Type*} [Fintype ι]

/-- Every nontrivial class `v` of Pauli operators lies in the stabilizer of the same number `C` of
`[[n, k]]` codes, and `(4 ^ n - 1) C = N (2 ^ (n - k) - 1)`, where `N` is the number of `[[n, k]]`
codes. -/
theorem card_sub_one_mul_card_mem_hat {k : ℕ} (hk : k ≤ Fintype.card ι) {v : Symp ι F2}
    (hv : v ≠ 0) :
    (4 ^ Fintype.card ι - 1) * Nat.card {S : StabCode ι // S.numLogical = k ∧ v ∈ S.hat} =
      Nat.card {S : StabCode ι // S.numLogical = k} * (2 ^ (Fintype.card ι - k) - 1) := by
  have h := LinearMap.BilinForm.card_sub_one_mul_card_mem
    (Symp.form_nondegenerate (ι := ι)) (Symp.form_isAlt (K := F2)) hv (Fintype.card ι - k)
  rw [Symp.finrank_eq, Nat.card_zmod, pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num] at h
  have h' : (4 ^ Fintype.card ι - 1) * Nat.card {W : Submodule F2 (Symp ι F2) //
        Symp.IsIsotropic W ∧ finrank F2 W = Fintype.card ι - k ∧ v ∈ W} =
      Nat.card {W : Submodule F2 (Symp ι F2) //
        Symp.IsIsotropic W ∧ finrank F2 W = Fintype.card ι - k} *
        (2 ^ (Fintype.card ι - k) - 1) := h
  have e1 : Nat.card {S : StabCode ι // S.numLogical = k ∧ v ∈ S.hat} =
      2 ^ (Fintype.card ι - k) * Nat.card {W : Submodule F2 (Symp ι F2) //
        Symp.IsIsotropic W ∧ finrank F2 W = Fintype.card ι - k ∧ v ∈ W} := by
    rw [← card_rank_eq_and]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun S ↦ by rw [numLogical_eq_iff hk])
  have e2 : Nat.card {S : StabCode ι // S.numLogical = k} =
      2 ^ (Fintype.card ι - k) * Nat.card {W : Submodule F2 (Symp ι F2) //
        Symp.IsIsotropic W ∧ finrank F2 W = Fintype.card ι - k} := by
    rw [← card_rank_eq]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun S ↦ numLogical_eq_iff hk)
  rw [e1, e2, mul_left_comm, h']
  ring

/-- A given nontrivial class of Pauli operators lies in the stabilizer of a random `[[n, k]]` code
with probability at most `2 ^ (-(n + k))`. -/
theorem card_mem_hat_div_le {k : ℕ} (hk : k ≤ Fintype.card ι) {v : Symp ι F2} (hv : v ≠ 0) :
    (Nat.card {S : StabCode ι // S.numLogical = k ∧ v ∈ S.hat} : ℝ) ≤
      Nat.card {S : StabCode ι // S.numLogical = k} / 2 ^ (Fintype.card ι + k) := by
  set n := Fintype.card ι with hn
  have h := card_sub_one_mul_card_mem_hat hk hv
  rw [← hn] at h
  have hle : 2 ^ (n - k) ≤ 4 ^ n := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hn0 : n ≠ 0 := by
    intro h0
    have : IsEmpty ι := Fintype.card_eq_zero_iff.1 h0
    exact hv (Subsingleton.elim _ _)
  have h4 : 1 < 4 ^ n := Nat.one_lt_pow hn0 (by norm_num)
  have hR : ((4 : ℝ) ^ n - 1) * Nat.card {S : StabCode ι // S.numLogical = k ∧ v ∈ S.hat} =
      Nat.card {S : StabCode ι // S.numLogical = k} * ((2 : ℝ) ^ (n - k) - 1) := by
    have h1 := congrArg (Nat.cast (R := ℝ)) h
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h4.le, Nat.cast_sub Nat.one_le_two_pow] at h1
    push_cast at h1
    exact h1
  have hleR : (2 : ℝ) ^ (n - k) ≤ 4 ^ n := by exact_mod_cast hle
  have h4R : (1 : ℝ) < 4 ^ n := by exact_mod_cast h4
  have hsplit : (4 : ℝ) ^ n = 2 ^ (n - k) * 2 ^ (n + k) := by
    rw [← pow_add, show n - k + (n + k) = 2 * n by omega, pow_mul]
    norm_num
  have hNnn : (0 : ℝ) ≤ Nat.card {S : StabCode ι // S.numLogical = k} := Nat.cast_nonneg _
  set N : ℝ := ((Nat.card {S : StabCode ι // S.numLogical = k} : ℕ) : ℝ)
  set C : ℝ := ((Nat.card {S : StabCode ι // S.numLogical = k ∧ v ∈ S.hat} : ℕ) : ℝ)
  have hp : (0 : ℝ) < 2 ^ (n + k) := by positivity
  rw [le_div_iff₀ hp]
  have h1 : (1 : ℝ) ≤ 2 ^ (n + k) := one_le_pow₀ (by norm_num)
  refine le_of_mul_le_mul_left ?_ (sub_pos.2 h4R)
  calc ((4 : ℝ) ^ n - 1) * (C * 2 ^ (n + k)) = N * ((2 ^ (n - k) - 1) * 2 ^ (n + k)) := by
        rw [← mul_assoc, hR, mul_assoc]
    _ ≤ N * (4 ^ n - 1) := by
        refine mul_le_mul_of_nonneg_left ?_ hNnn
        rw [sub_mul, ← hsplit, one_mul]
        linarith
    _ = (4 ^ n - 1) * N := mul_comm _ _

/-- The stabilizer of `S` has generators that are each supported in one of the sets of qubits of
the family `𝓡`: up to signs, it is generated by its elements supported in these sets. -/
def HasGeneratorsIn (S : StabCode ι) (𝓡 : Finset (Finset ι)) : Prop :=
  S.hat = Submodule.span F2 {v | v ∈ S.hat ∧ ∃ A ∈ 𝓡, ∀ i ∉ A, v (Sum.inl i) = 0 ∧
    v (Sum.inr i) = 0}

/-- **A random stabilizer code is unlikely to have local generators.** The fraction of the
`[[n, k]]` stabilizer codes, `k < n`, whose stabilizer is generated by operators supported in sets
of the family `𝓡` is at most `∑_{A ∈ 𝓡} 4 ^ |A| / 2 ^ (n + k)` (Gottesman, introduction to
Chapter 17). -/
theorem card_hasGeneratorsIn_div_le {k : ℕ} (hk : k < Fintype.card ι) (𝓡 : Finset (Finset ι)) :
    (Nat.card {S : StabCode ι // S.numLogical = k ∧ S.HasGeneratorsIn 𝓡} : ℝ) ≤
      Nat.card {S : StabCode ι // S.numLogical = k} *
        ((∑ A ∈ 𝓡, 4 ^ #A : ℕ) / 2 ^ (Fintype.card ι + k)) := by
  classical
  let _ : Fintype (StabCode ι) := Fintype.ofFinite _
  -- the classes supported in `A`
  let E : Finset ι → Finset (Symp ι F2) := fun A ↦
    univ.filter fun v ↦ ∀ i ∉ A, v (Sum.inl i) = 0 ∧ v (Sum.inr i) = 0
  have hE : ∀ A, #(E A) ≤ 4 ^ #A := by
    intro A
    let r : Symp ι F2 → (A → F2 × F2) := fun v a ↦ (v (Sum.inl a.val), v (Sum.inr a.val))
    have hinj : Set.InjOn r (E A) := by
      intro v hv w hw hvw
      have hv' := (mem_filter.1 hv).2
      have hw' := (mem_filter.1 hw).2
      funext j
      rcases j with i | i
      · by_cases hi : i ∈ A
        · exact congrArg Prod.fst (congrFun hvw ⟨i, hi⟩)
        · rw [(hv' i hi).1, (hw' i hi).1]
      · by_cases hi : i ∈ A
        · exact congrArg Prod.snd (congrFun hvw ⟨i, hi⟩)
        · rw [(hv' i hi).2, (hw' i hi).2]
    calc #(E A) ≤ #(univ : Finset (A → F2 × F2)) :=
          card_le_card_of_injOn r (fun _ _ ↦ mem_univ _) hinj
      _ = 4 ^ #A := by simp [Fintype.card_prod, ZMod.card]
  let L : Finset (Symp ι F2) := (𝓡.biUnion E).erase 0
  let G : Symp ι F2 → Finset (StabCode ι) := fun v ↦
    univ.filter fun S ↦ S.numLogical = k ∧ v ∈ S.hat
  let good : Finset (StabCode ι) := univ.filter fun S ↦ S.numLogical = k ∧ S.HasGeneratorsIn 𝓡
  have hsub : good ⊆ L.biUnion G := by
    intro S hS
    obtain ⟨-, hSk, hSg⟩ := mem_filter.1 hS
    by_contra hnot
    have hbot : S.hat = ⊥ := by
      rw [hSg, Submodule.span_eq_bot]
      rintro v ⟨hv, A, hA, hvA⟩
      by_contra hv0
      exact hnot (mem_biUnion.2 ⟨v, mem_erase.2 ⟨hv0, mem_biUnion.2 ⟨A, hA,
        mem_filter.2 ⟨mem_univ _, hvA⟩⟩⟩, mem_filter.2 ⟨mem_univ _, hSk, hv⟩⟩)
    have hrank := S.rank_add_numLogical
    rw [rank, hbot, finrank_bot] at hrank
    omega
  set N : ℝ := ((Nat.card {S : StabCode ι // S.numLogical = k} : ℕ) : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hG : ∀ v ∈ L, (#(G v) : ℝ) ≤ N / 2 ^ (Fintype.card ι + k) := by
    intro v hv
    have h := card_mem_hat_div_le hk.le (mem_erase.1 hv).1
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  have hL : (#L : ℝ) ≤ ((∑ A ∈ 𝓡, 4 ^ #A : ℕ) : ℝ) := by
    have : #L ≤ ∑ A ∈ 𝓡, 4 ^ #A :=
      (card_erase_le.trans card_biUnion_le).trans (sum_le_sum fun A _ ↦ hE A)
    exact_mod_cast this
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc (#good : ℝ) ≤ ((∑ v ∈ L, #(G v) : ℕ) : ℝ) := by
        exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ = ∑ v ∈ L, (#(G v) : ℝ) := by push_cast; rfl
    _ ≤ ∑ _v ∈ L, N / 2 ^ (Fintype.card ι + k) := sum_le_sum hG
    _ = #L * (N / 2 ^ (Fintype.card ι + k)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ((∑ A ∈ 𝓡, 4 ^ #A : ℕ) : ℝ) * (N / 2 ^ (Fintype.card ι + k)) := by gcongr
    _ = _ := by ring

/-- For `R` allowed sets of at most `b` qubits, the fraction of the `[[n, k]]` stabilizer codes,
`k < n`, with generators supported in these sets is at most `R 4 ^ b / 2 ^ (n + k)`: it is
exponentially small in `n` if `b` is fixed and `R` grows polynomially with `n`. -/
theorem card_hasGeneratorsIn_div_le' {k b : ℕ} (hk : k < Fintype.card ι) (𝓡 : Finset (Finset ι))
    (hb : ∀ A ∈ 𝓡, #A ≤ b) :
    (Nat.card {S : StabCode ι // S.numLogical = k ∧ S.HasGeneratorsIn 𝓡} : ℝ) ≤
      Nat.card {S : StabCode ι // S.numLogical = k} *
        (#𝓡 * 4 ^ b / 2 ^ (Fintype.card ι + k)) := by
  refine (card_hasGeneratorsIn_div_le hk 𝓡).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have : ∑ A ∈ 𝓡, 4 ^ #A ≤ #𝓡 * 4 ^ b := by
    rw [← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun A hA ↦ Nat.pow_le_pow_right (by norm_num) (hb A hA)
  exact_mod_cast this

end StabCode
