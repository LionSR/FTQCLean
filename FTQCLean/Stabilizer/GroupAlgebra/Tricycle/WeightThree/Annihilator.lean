/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.GroupAlgebra.Tricycle.WeightThree.Basis

/-!
# Periodic annihilators of three-term elements

In characteristic two, on a finite abelian 2-group, `1 + α δ_s + β δ_t` has a 2-periodic
annihilator.
-/

open Finset Matrix Module

namespace Tricycle

section TwoGenPeriodicAnn

private theorem exists_unit_mul_eq_uGen_add_vPoly {K : Type*} [Field K] (h2K : (2 : K) = 0)
    {a b : ℕ} (ha : 1 ≤ a) {u : AddMonoidAlgebra K (Pab a b)}
    (haug : augHom u = 0) (hlin : lin1 a b u ≠ 0) :
    ∃ (w : AddMonoidAlgebra K (Pab a b)) (c : Fin (2 ^ b) → K),
      IsUnit w ∧ c ⟨0, Nat.pow_pos (by omega)⟩ = 0 ∧
      w * u = uGen K a b + ∑ j : Fin (2 ^ b), c j • (vGen K a b) ^ j.val := by
  let : NeZero (2 ^ a) := ⟨by positivity⟩
  let : NeZero (2 ^ b) := ⟨by positivity⟩
  have h2R : (2 : AddMonoidAlgebra K (Pab a b)) = 0 := by
    rw [← one_add_one_eq_two, AddMonoidAlgebra.one_def, ← AddMonoidAlgebra.single_add,
      one_add_one_eq_two, h2K]
    simp
  have hexp : ∀ g : Pab a b, (2 ^ (a + b)) • g = 0 := fun ⟨x, y⟩ => by
    ext
    · simp [Prod.smul_mk, nsmul_eq_mul, pow_add]
    · simp [Prod.smul_mk, nsmul_eq_mul, pow_add]
  obtain ⟨c0, f₀, g, hu_eq⟩ := exists_decomp_uGen_vGen h2K a b u
  have hc0 : c0 = 0 := by
    have h1 := congrArg augHom hu_eq
    rw [haug, map_add, map_add, map_smul, map_one, smul_eq_mul, mul_one, map_mul, augK_vGen h2K,
      zero_mul, add_zero, map_mul, augK_uGen h2K, zero_mul, add_zero] at h1
    exact h1.symm
  rw [hc0, zero_smul, zero_add] at hu_eq
  have hg_aug : augHom g ≠ 0 := by
    have h1 := congrArg (lin1 a b) hu_eq
    rw [lin1_add, mul_comm (vGen K a b), lin1_mul_of_augK_zero h2K ha _ _ (augK_vGen h2K a b),
      lin1_vGen, mul_zero, zero_add, mul_comm (uGen K a b),
      lin1_mul_of_augK_zero h2K ha _ _ (augK_uGen h2K a b), lin1_uGen ha, mul_one] at h1
    rw [← h1]; exact hlin
  obtain ⟨gi, hgi⟩ := isUnit_iff_exists_inv.1 (isUnit_of_augK_ne_zero h2K hexp hg_aug)
  have hstep : ∀ t : ℕ, 1 ≤ t →
      ∃ (w h : AddMonoidAlgebra K (Pab a b)) (c : Fin (2 ^ b) → K),
        c ⟨0, Nat.pow_pos (by omega)⟩ = 0 ∧
        w * u = uGen K a b + (∑ j : Fin (2 ^ b), c j • (vGen K a b) ^ j.val) +
          (vGen K a b) ^ t * h := by
    intro t ht
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases ht0 : t = 0
      · subst ht0
        refine ⟨gi, gi * f₀, 0, rfl, ?_⟩
        simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, zero_add, pow_one]
        grind
      · obtain ⟨w, h, c, hc0', hw⟩ := ih (by omega)
        obtain ⟨α, h₁, h₂, hh⟩ := exists_decomp_uGen_vGen h2K a b h
        have hfv : ∃ p : AddMonoidAlgebra K (Pab a b),
            (∑ j : Fin (2 ^ b), c j • (vGen K a b) ^ j.val) + (vGen K a b) ^ t * h =
              vGen K a b * p := by
          refine ⟨(∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ b) => 0 < j.val),
              c j • (vGen K a b) ^ (j.val - 1)) + (vGen K a b) ^ (t - 1) * h, ?_⟩
          rw [mul_add, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ t)]
          congr 1
          classical
          rw [Finset.mul_sum,
            ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (2 ^ b) => 0 < j.val)]
          have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ b) => ¬ 0 < j.val),
              c j • (vGen K a b) ^ j.val = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            have hle : ¬ 0 < j.val := (Finset.mem_filter.1 hj).2
            have hjv0 : j.val = 0 := by omega
            have hj0 : j = ⟨0, Nat.pow_pos (by omega)⟩ := Fin.ext hjv0
            rw [hj0, hc0', zero_smul]
          rw [hzero, add_zero]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjpos : 0 < j.val := (Finset.mem_filter.1 hj).2
          rw [mul_smul_comm, ← pow_succ', Nat.sub_add_cancel hjpos]
        obtain ⟨p, hp⟩ := hfv
        have hu_mod : uGen K a b + vGen K a b * p = w * u := by rw [← hp, ← add_assoc, hw]
        by_cases htlt : t < 2 ^ b
        · classical
          let c' : Fin (2 ^ b) → K := Function.update c ⟨t, htlt⟩ (c ⟨t, htlt⟩ + α)
          have hc'0 : c' ⟨0, Nat.pow_pos (by omega)⟩ = 0 := by
            dsimp only [c']
            rw [Function.update_of_ne (by intro heq; exact ht0 (congrArg Fin.val heq).symm)]
            exact hc0'
          have hsum_c' : ∑ j : Fin (2 ^ b), c' j • (vGen K a b) ^ j.val =
              (∑ j : Fin (2 ^ b), c j • (vGen K a b) ^ j.val) + α • (vGen K a b) ^ t := by
            dsimp only [c']
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨t, htlt⟩),
              ← Finset.add_sum_erase _ (fun j : Fin (2 ^ b) => c j • (vGen K a b) ^ j.val)
                (Finset.mem_univ ⟨t, htlt⟩), Function.update_self, add_smul]
            have heq : ∑ j ∈ Finset.univ.erase ⟨t, htlt⟩,
                Function.update c ⟨t, htlt⟩ (c ⟨t, htlt⟩ + α) j • (vGen K a b) ^ j.val =
                ∑ j ∈ Finset.univ.erase ⟨t, htlt⟩, c j • (vGen K a b) ^ j.val :=
              Finset.sum_congr rfl fun j hj => by
                rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
            rw [heq]; abel
          refine ⟨w + (vGen K a b) ^ t * h₂ * w, h₁ + p * h₂, c', hc'0, ?_⟩
          rw [hsum_c']
          have hαmul : (vGen K a b) ^ t * (α • (1 : AddMonoidAlgebra K (Pab a b))) =
              α • (vGen K a b) ^ t := by
            rw [mul_smul_comm, mul_one]
          calc
            (w + (vGen K a b) ^ t * h₂ * w) * u
                = w * u + (vGen K a b) ^ t * h₂ * (w * u) := by ring
            _ = (uGen K a b + (∑ j : Fin (2 ^ b), c j • (vGen K a b) ^ j.val) +
                  (vGen K a b) ^ t * (α • 1 + vGen K a b * h₁ + uGen K a b * h₂)) +
                  (vGen K a b) ^ t * h₂ * (uGen K a b + vGen K a b * p) := by
                conv_lhs => rhs; rw [← hu_mod]
                rw [hw, hh]
            _ = uGen K a b + ((∑ j : Fin (2 ^ b), c j • (vGen K a b) ^ j.val) +
                  α • (vGen K a b) ^ t) + (vGen K a b) ^ (t + 1) * (h₁ + p * h₂) +
                  ((vGen K a b) ^ t * h₂ * uGen K a b +
                    (vGen K a b) ^ t * h₂ * uGen K a b) := by
                rw [mul_add, mul_add, hαmul, pow_succ]
                ring
            _ = uGen K a b + ((∑ j : Fin (2 ^ b), c j • (vGen K a b) ^ j.val) +
                  α • (vGen K a b) ^ t) + (vGen K a b) ^ (t + 1) * (h₁ + p * h₂) := by
                rw [add_self_of_two_eq_zero h2R, add_zero]
        · have hvt : (vGen K a b) ^ t = 0 := by
            have hle : 2 ^ b ≤ t := by omega
            calc
              (vGen K a b) ^ t = (vGen K a b) ^ (2 ^ b) * (vGen K a b) ^ (t - 2 ^ b) := by
                rw [← pow_add, Nat.add_sub_of_le hle]
              _ = 0 := by rw [vGen_pow_eq_zero h2K, zero_mul]
          refine ⟨w, 0, c, hc0', ?_⟩
          rw [hw, hvt, zero_mul, mul_zero]
  obtain ⟨w, h, c, hc0', hw⟩ := hstep (2 ^ b) (Nat.one_le_pow _ _ (by omega))
  rw [vGen_pow_eq_zero h2K, zero_mul, add_zero] at hw
  have haug_w : augHom w ≠ 0 := by
    have h1 := congrArg (lin1 a b) hw
    have hsum_lin : lin1 a b (∑ j : Fin (2 ^ b), c j • (vGen K a b) ^ j.val) = 0 := by
      have hlin_sum : ∀ (s : Finset (Fin (2 ^ b)))
          (f : Fin (2 ^ b) → AddMonoidAlgebra K (Pab a b)),
          lin1 a b (∑ x ∈ s, f x) = ∑ x ∈ s, lin1 a b (f x) := fun s f => by
        classical
        induction s using Finset.induction_on with
        | empty => simp [lin1]
        | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, lin1_add, ih]
      rw [hlin_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [lin1_smul]
      cases hj : j.val with
      | zero =>
        have : j = ⟨0, Nat.pow_pos (by omega)⟩ := Fin.ext hj
        rw [this, hc0', zero_mul]
      | succ k =>
        rw [pow_succ', mul_comm (vGen K a b),
          lin1_mul_of_augK_zero h2K ha _ _ (augK_vGen h2K a b), lin1_vGen, mul_zero, mul_zero]
    rw [lin1_mul_of_augK_zero h2K ha w u haug, lin1_add, lin1_uGen ha, hsum_lin, add_zero] at h1
    intro h0
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  exact ⟨w, c, isUnit_of_augK_ne_zero h2K hexp haug_w, hc0', hw⟩

private theorem exists_vPow_kill_of_vPoly {K : Type*} [Field K] (h2K : (2 : K) = 0)
    (a b : ℕ) (c : Fin (2 ^ b) → K) (hc0 : c ⟨0, Nat.pow_pos (by omega)⟩ = 0) :
    let U := uGen K a b
    let V := vGen K a b
    let fV : AddMonoidAlgebra K (Pab a b) := ∑ j : Fin (2 ^ b), c j • V ^ j.val
    let w₀ : AddMonoidAlgebra K (Pab a b) := U + fV
    ∃ (M : ℕ), 1 ≤ M ∧ M ≤ 2 ^ b ∧
      V ^ (2 ^ b - M) * fV ^ (2 ^ a) = 0 ∧
      ∃ r : AddMonoidAlgebra K (Pab a b), V ^ M = w₀ * r := by
  classical
  let : NeZero (2 ^ a) := ⟨by positivity⟩
  let : NeZero (2 ^ b) := ⟨by positivity⟩
  have h2R : (2 : AddMonoidAlgebra K (Pab a b)) = 0 := by
    rw [← one_add_one_eq_two, AddMonoidAlgebra.one_def, ← AddMonoidAlgebra.single_add,
      one_add_one_eq_two, h2K]
    simp
  have hexp : ∀ g : Pab a b, (2 ^ (a + b)) • g = 0 := fun ⟨x, y⟩ => by
    ext
    · simp [Prod.smul_mk, nsmul_eq_mul, pow_add]
    · simp [Prod.smul_mk, nsmul_eq_mul, pow_add]
  intro U V fV w₀
  by_cases hall : ∀ j : Fin (2 ^ b), c j = 0
  · have hf0 : fV = 0 := Finset.sum_eq_zero fun j _ => by rw [hall j, zero_smul]
    refine ⟨2 ^ b, Nat.one_le_pow _ _ (by omega), le_rfl, ?_, 0, ?_⟩
    · rw [hf0, zero_pow (Nat.pos_iff_ne_zero.1 (Nat.pow_pos (by omega))), mul_zero]
    · rw [vGen_pow_eq_zero h2K, mul_zero]
  · push Not at hall
    have hex : ∃ n : ℕ, ∃ hn : n < 2 ^ b, c ⟨n, hn⟩ ≠ 0 := by
      obtain ⟨j, hj⟩ := hall; exact ⟨j.val, j.isLt, hj⟩
    let k := Nat.find hex
    obtain ⟨hklt, hck⟩ := Nat.find_spec hex
    have hkpos : 1 ≤ k := by
      by_contra hlt
      have hk0 : k = 0 := by omega
      have : (⟨k, hklt⟩ : Fin (2 ^ b)) = ⟨0, Nat.pow_pos (by omega)⟩ := Fin.ext hk0
      rw [this] at hck
      exact hck hc0
    let v₀ : AddMonoidAlgebra K (Pab a b) :=
      ∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ b) => k ≤ j.val),
        c j • V ^ (j.val - k)
    have hfV_eq : fV = V ^ k * v₀ := by
      dsimp only [fV, v₀]
      rw [Finset.mul_sum,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (2 ^ b) => k ≤ j.val)]
      have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ b) => ¬ k ≤ j.val),
          c j • V ^ j.val = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjlt : j.val < k := by have := (Finset.mem_filter.1 hj).2; omega
        have hcj : c j = 0 := by
          by_contra hne
          exact Nat.find_min hex hjlt ⟨j.isLt, hne⟩
        rw [hcj, zero_smul]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hkj : k ≤ j.val := (Finset.mem_filter.1 hj).2
      rw [mul_smul_comm, ← pow_add, Nat.add_sub_of_le hkj]
    have hv₀_aug : augHom v₀ = c ⟨k, hklt⟩ := by
      dsimp only [v₀]
      rw [map_sum, Finset.sum_eq_single ⟨k, hklt⟩]
      · rw [Nat.sub_self, pow_zero, map_smul, map_one, smul_eq_mul, mul_one]
      · intro j hj hne
        have hkj : k ≤ j.val := (Finset.mem_filter.1 hj).2
        have hgt : 0 < j.val - k := by
          have : j.val ≠ k := fun h => hne (Fin.ext h)
          omega
        rw [map_smul, ← Nat.sub_add_cancel hgt, pow_succ', map_mul, augK_vGen h2K,
          zero_mul, smul_zero]
      · intro hnot
        exfalso; exact hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl⟩)
    have hv₀U : IsUnit (v₀ ^ (2 ^ a)) := by
      apply isUnit_of_augK_ne_zero h2K hexp
      rw [map_pow, hv₀_aug]
      exact pow_ne_zero _ hck
    obtain ⟨vi, hvi⟩ := isUnit_iff_exists_inv.1 hv₀U
    let M := min (2 ^ b) (k * 2 ^ a)
    have hM1 : 1 ≤ M := le_min (Nat.one_le_pow _ _ (by omega))
      (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
    have hMb : M ≤ 2 ^ b := min_le_left _ _
    refine ⟨M, hM1, hMb, ?_, ?_⟩
    · rw [hfV_eq, mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]
      have hge : 2 ^ b ≤ (2 ^ b - M) + k * 2 ^ a := by
        have : M ≤ k * 2 ^ a := min_le_right _ _
        omega
      calc
        V ^ (2 ^ b - M + k * 2 ^ a) * v₀ ^ (2 ^ a)
            = V ^ (2 ^ b) * (V ^ (2 ^ b - M + k * 2 ^ a - 2 ^ b) * v₀ ^ (2 ^ a)) := by
              rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hge]
        _ = 0 := by rw [vGen_pow_eq_zero h2K, zero_mul]
    · by_cases hle : 2 ^ b ≤ k * 2 ^ a
      · have hMeq : M = 2 ^ b := min_eq_left hle
        exact ⟨0, by rw [hMeq, vGen_pow_eq_zero h2K, mul_zero]⟩
      · have hMeq : M = k * 2 ^ a := min_eq_right (by omega)
        have hw₀_pow : w₀ ^ (2 ^ a) = V ^ M * v₀ ^ (2 ^ a) := by
          dsimp only [w₀]
          rw [pow_two_pow_add_charTwo h2R, uGen_pow_eq_zero h2K, zero_add, hfV_eq, mul_pow,
            ← pow_mul, hMeq]
        refine ⟨w₀ ^ (2 ^ a - 1) * vi, ?_⟩
        have hpos : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by omega)
        calc
          V ^ M = V ^ M * (v₀ ^ (2 ^ a) * vi) := by rw [hvi, mul_one]
          _ = (V ^ M * v₀ ^ (2 ^ a)) * vi := by ring
          _ = w₀ ^ (2 ^ a) * vi := by rw [← hw₀_pow]
          _ = w₀ * (w₀ ^ (2 ^ a - 1) * vi) := by rw [← mul_assoc, ← pow_succ',
              Nat.sub_add_cancel hpos]

private theorem finrank_range_mulLeft_ge_of_vPow {K : Type*} [Field K] {a b M : ℕ}
    {q : AddMonoidAlgebra K (Pab a b)}
    (htop_ne : (vGen K a b) ^ (M - 1) * q ≠ 0)
    (hVMq : (vGen K a b) ^ M * q = 0) :
    M ≤ Module.finrank K (LinearMap.range (LinearMap.mulLeft K q)) := by
  classical
  let V := vGen K a b
  let mulQ : AddMonoidAlgebra K (Pab a b) →ₗ[K] AddMonoidAlgebra K (Pab a b) :=
    LinearMap.mulLeft K q
  let φ : (Fin M → K) →ₗ[K] LinearMap.range mulQ :=
    { toFun := fun cs => ⟨∑ j : Fin M, cs j • (V ^ j.val * q),
        Submodule.sum_mem _ fun j _ =>
          Submodule.smul_mem _ _ ⟨V ^ j.val, by change q * V ^ j.val = V ^ j.val * q; ring⟩⟩
      map_add' := fun c₁ c₂ => Subtype.ext (by
        change (∑ j : Fin M, (c₁ j + c₂ j) • (V ^ j.val * q)) =
          (∑ j : Fin M, c₁ j • (V ^ j.val * q)) + ∑ j : Fin M, c₂ j • (V ^ j.val * q)
        simp_rw [add_smul, Finset.sum_add_distrib])
      map_smul' := fun k cs => Subtype.ext (by
        change (∑ j : Fin M, (k * cs j) • (V ^ j.val * q)) =
          k • ∑ j : Fin M, cs j • (V ^ j.val * q)
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [smul_smul]) }
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro cs hcs
    by_contra hne
    have hex : ∃ n : ℕ, ∃ hn : n < M, cs ⟨n, hn⟩ ≠ 0 := by
      have : ∃ j : Fin M, cs j ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨j, hj⟩ := this; exact ⟨j.val, j.isLt, hj⟩
    let r := Nat.find hex
    obtain ⟨hrlt, hcr⟩ := Nat.find_spec hex
    have hsum0 : ∑ j : Fin M, cs j • (V ^ j.val * q) = 0 := congrArg Subtype.val hcs
    have hmul := congrArg (V ^ (M - 1 - r) * ·) hsum0
    rw [mul_zero, Finset.mul_sum] at hmul
    have hsingle : ∑ j : Fin M, V ^ (M - 1 - r) * (cs j • (V ^ j.val * q)) =
        cs ⟨r, hrlt⟩ • (V ^ (M - 1) * q) := by
      rw [Finset.sum_eq_single ⟨r, hrlt⟩]
      · rw [mul_smul_comm, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega : r ≤ M - 1)]
      · intro j _ hne_j
        by_cases hjlt : j.val < r
        · have hcj : cs j = 0 := by
            by_contra h0; exact Nat.find_min hex hjlt ⟨j.isLt, h0⟩
          rw [hcj, zero_smul, mul_zero]
        · have hge : M ≤ M - 1 - r + j.val := by
            have : j.val ≠ r := fun h => hne_j (Fin.ext h)
            omega
          rw [mul_smul_comm, ← mul_assoc, ← pow_add]
          calc
            cs j • (V ^ (M - 1 - r + j.val) * q)
                = cs j • ((V ^ (M - 1 - r + j.val - M) * V ^ M) * q) := by
                  rw [← pow_add, Nat.sub_add_cancel hge]
            _ = cs j • (V ^ (M - 1 - r + j.val - M) * (V ^ M * q)) := by rw [mul_assoc]
            _ = 0 := by rw [hVMq, mul_zero, smul_zero]
      · simp
    rw [hsingle] at hmul
    exact htop_ne ((smul_eq_zero.1 hmul).resolve_left hcr)
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [Module.finrank_pi, Fintype.card_fin] at hle

private theorem finrank_ker_mulLeft_le_of_vPow {K : Type*} [Field K] (h2K : (2 : K) = 0)
    (a b M : ℕ) (c : Fin (2 ^ b) → K)
    {rM : AddMonoidAlgebra K (Pab a b)}
    (hrM : (vGen K a b) ^ M =
      (uGen K a b + ∑ j : Fin (2 ^ b), c j • (vGen K a b) ^ j.val) * rM) :
    Module.finrank K (LinearMap.ker (LinearMap.mulLeft K
      (uGen K a b + ∑ j : Fin (2 ^ b), c j • (vGen K a b) ^ j.val))) ≤ M := by
  classical
  have h2R : (2 : AddMonoidAlgebra K (Pab a b)) = 0 := by
    rw [← one_add_one_eq_two, AddMonoidAlgebra.one_def, ← AddMonoidAlgebra.single_add,
      one_add_one_eq_two, h2K]
    simp
  let U := uGen K a b
  let V := vGen K a b
  let fV : AddMonoidAlgebra K (Pab a b) := ∑ j : Fin (2 ^ b), c j • V ^ j.val
  let w₀ : AddMonoidAlgebra K (Pab a b) := U + fV
  let mulW₀ : AddMonoidAlgebra K (Pab a b) →ₗ[K] AddMonoidAlgebra K (Pab a b) :=
    LinearMap.mulLeft K w₀
  let S : Submodule K (AddMonoidAlgebra K (Pab a b)) :=
    Submodule.span K (Set.range (fun j : Fin M => V ^ j.val))
  have hVpow_mem : ∀ n : ℕ, V ^ n ∈ LinearMap.range mulW₀ ⊔ S := fun n => by
    by_cases hlt : n < M
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨n, hlt⟩, rfl⟩)
    · exact Submodule.mem_sup_left ⟨rM * V ^ (n - M), by
        change w₀ * (rM * V ^ (n - M)) = V ^ n
        rw [← mul_assoc, ← hrM, ← pow_add, Nat.add_sub_of_le (by omega)]⟩
  have hUpow_mem : ∀ i : ℕ, ∀ j : ℕ, U ^ i * V ^ j ∈ LinearMap.range mulW₀ ⊔ S := by
    intro i
    induction i with
    | zero => intro j; rw [pow_zero, one_mul]; exact hVpow_mem j
    | succ i ih =>
      intro j
      have hstep : U ^ (i + 1) * V ^ j = w₀ * (U ^ i * V ^ j) + fV * (U ^ i * V ^ j) := by
        dsimp only [w₀]
        grind
      rw [hstep]
      refine Submodule.add_mem _ (Submodule.mem_sup_left ⟨U ^ i * V ^ j, rfl⟩) ?_
      dsimp only [fV]
      rw [Finset.sum_mul]
      refine Submodule.sum_mem _ fun l _ => ?_
      rw [smul_mul_assoc]
      refine Submodule.smul_mem _ _ ?_
      have hcomm : V ^ l.val * (U ^ i * V ^ j) = U ^ i * V ^ (l.val + j) := by
        rw [pow_add]; ring
      rw [hcomm]
      exact ih (l.val + j)
  have htop : LinearMap.range mulW₀ ⊔ S = ⊤ := by
    rw [eq_top_iff]
    intro r _
    obtain ⟨cs, rfl⟩ := (uvBasisMap_bijective h2K a b).2 r
    change ∑ p : Fin (2 ^ a) × Fin (2 ^ b), cs p • (U ^ p.1.val * V ^ p.2.val) ∈ _
    exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (hUpow_mem p.1.val p.2.val)
  have hS_le : Module.finrank K S ≤ M := by
    have hfin := finrank_span_le_card (R := K) (Set.range (fun j : Fin M => V ^ j.val))
    have hle_card : (Set.range (fun j : Fin M => V ^ j.val)).toFinset.card ≤ M := by
      rw [Set.toFinset_card]
      exact (Fintype.card_range_le (fun j : Fin M => V ^ j.val)).trans (by rw [Fintype.card_fin])
    exact hfin.trans hle_card
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range mulW₀) S
  rw [htop, finrank_top] at hsup
  have hrn := LinearMap.finrank_range_add_finrank_ker mulW₀
  change Module.finrank K (LinearMap.ker mulW₀) ≤ M
  omega

private theorem exists_periodic_ann_of_lin1_ne_zero {K : Type*} [Field K] (h2K : (2 : K) = 0)
    {a b : ℕ} (ha : 1 ≤ a) {u : AddMonoidAlgebra K (Pab a b)}
    (haug : augHom u = 0) (hlin : lin1 a b u ≠ 0) :
    ∃ q : AddMonoidAlgebra K (Pab a b),
      q * u = 0 ∧ q * q = 0 ∧
      (∀ y, y * u = 0 → ∃ y', y = q * y') ∧
      (∀ y, y * q = 0 → ∃ y', y = u * y') := by
  classical
  let : NeZero (2 ^ a) := ⟨by positivity⟩
  let : NeZero (2 ^ b) := ⟨by positivity⟩
  have h2R : (2 : AddMonoidAlgebra K (Pab a b)) = 0 := by
    rw [← one_add_one_eq_two, AddMonoidAlgebra.one_def, ← AddMonoidAlgebra.single_add,
      one_add_one_eq_two, h2K]
    simp
  obtain ⟨w, c, hwU, hc0, hw⟩ := exists_unit_mul_eq_uGen_add_vPoly h2K ha haug hlin
  obtain ⟨wi, hwi⟩ := isUnit_iff_exists_inv.1 hwU
  let U := uGen K a b
  let V := vGen K a b
  let fV : AddMonoidAlgebra K (Pab a b) := ∑ j : Fin (2 ^ b), c j • V ^ j.val
  let w₀ : AddMonoidAlgebra K (Pab a b) := U + fV
  have hw₀ : w * u = w₀ := hw
  have hfV_mul : ∃ f', fV = V * f' := by
    refine ⟨∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ b) => 0 < j.val),
      c j • V ^ (j.val - 1), ?_⟩
    dsimp only [fV]
    rw [Finset.mul_sum,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (2 ^ b) => 0 < j.val)]
    have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ b) => ¬ 0 < j.val),
        c j • V ^ j.val = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hle : ¬ 0 < j.val := (Finset.mem_filter.1 hj).2
      have hjv0 : j.val = 0 := by omega
      have hj0 : j = ⟨0, Nat.pow_pos (by omega)⟩ := Fin.ext hjv0
      rw [hj0, hc0, zero_smul]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjpos : 0 < j.val := (Finset.mem_filter.1 hj).2
    rw [mul_smul_comm, ← pow_succ', Nat.sub_add_cancel hjpos]
  obtain ⟨M, hM1, hMb, hkill, rM, hrM⟩ := exists_vPow_kill_of_vPoly h2K a b c hc0
  let d := 2 ^ b - M
  let q : AddMonoidAlgebra K (Pab a b) := V ^ d * w₀ ^ (2 ^ a - 1)
  have ha2 : 2 ≤ 2 ^ a := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha
  have hqw₀ : q * w₀ = 0 := by
    dsimp only [q]
    calc
      V ^ d * w₀ ^ (2 ^ a - 1) * w₀ = V ^ d * w₀ ^ (2 ^ a) := by
        rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ a)]
      _ = V ^ d * (U ^ (2 ^ a) + fV ^ (2 ^ a)) := by
        dsimp only [w₀]; rw [pow_two_pow_add_charTwo h2R]
      _ = V ^ d * fV ^ (2 ^ a) := by rw [uGen_pow_eq_zero h2K, zero_add]
      _ = 0 := hkill
  have hqq : q * q = 0 := by
    dsimp only [q]
    have hsplit : 2 ^ a - 1 + (2 ^ a - 1) = (2 ^ a - 1) + 1 + (2 ^ a - 2) := by omega
    grind
  have htop_q : V ^ (M - 1) * q = U ^ (2 ^ a - 1) * V ^ (2 ^ b - 1) := by
    obtain ⟨f', hf'⟩ := hfV_mul
    have hsum_d : M - 1 + d = 2 ^ b - 1 := by omega
    have hVfV : V ^ (2 ^ b - 1) * fV = 0 := by
      rw [hf', ← mul_assoc, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega)),
        vGen_pow_eq_zero h2K, zero_mul]
    have hpow_drop : ∀ n : ℕ, V ^ (2 ^ b - 1) * (U + fV) ^ n = V ^ (2 ^ b - 1) * U ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        grind
    dsimp only [q, w₀]
    rw [← mul_assoc, ← pow_add, hsum_d, hpow_drop, mul_comm]
  have htop_ne : V ^ (M - 1) * q ≠ 0 := by
    rw [htop_q]; exact uGen_top_mul_vGen_top_ne_zero h2K a b
  have hVMq : V ^ M * q = 0 := by
    rw [hrM, mul_comm w₀ rM, mul_assoc, mul_comm w₀ q, hqw₀, mul_zero]
  let mulW₀ : AddMonoidAlgebra K (Pab a b) →ₗ[K] AddMonoidAlgebra K (Pab a b) :=
    LinearMap.mulLeft K w₀
  let mulQ : AddMonoidAlgebra K (Pab a b) →ₗ[K] AddMonoidAlgebra K (Pab a b) :=
    LinearMap.mulLeft K q
  have hQ_le_ker : LinearMap.range mulQ ≤ LinearMap.ker mulW₀ := by
    rintro _ ⟨y, rfl⟩
    change w₀ * (q * y) = 0
    rw [← mul_assoc, mul_comm w₀ q, hqw₀, zero_mul]
  have hW₀_le_ker : LinearMap.range mulW₀ ≤ LinearMap.ker mulQ := by
    rintro _ ⟨y, rfl⟩
    change q * (w₀ * y) = 0
    rw [← mul_assoc, hqw₀, zero_mul]
  have hM_le_rankQ : M ≤ Module.finrank K (LinearMap.range mulQ) :=
    finrank_range_mulLeft_ge_of_vPow htop_ne hVMq
  have hker_le_M : Module.finrank K (LinearMap.ker mulW₀) ≤ M :=
    finrank_ker_mulLeft_le_of_vPow h2K a b M c hrM
  have hfin_eq : Module.finrank K (LinearMap.range mulQ) =
      Module.finrank K (LinearMap.ker mulW₀) := by
    have hle := Submodule.finrank_mono hQ_le_ker
    omega
  have hQ_eq_ker : LinearMap.range mulQ = LinearMap.ker mulW₀ :=
    Submodule.eq_of_le_of_finrank_eq hQ_le_ker hfin_eq
  have hrnW₀ := LinearMap.finrank_range_add_finrank_ker mulW₀
  have hrnQ := LinearMap.finrank_range_add_finrank_ker mulQ
  have hW₀_eq_ker : LinearMap.range mulW₀ = LinearMap.ker mulQ :=
    Submodule.eq_of_le_of_finrank_eq hW₀_le_ker (by omega)
  refine ⟨q, ?_, hqq, ?_, ?_⟩
  · calc
      q * u = (q * (w * u)) * wi := by
        grind
      _ = 0 := by rw [hw₀, hqw₀, zero_mul]
  · intro y hy
    have hy' : y ∈ LinearMap.ker mulW₀ := by
      change w₀ * y = 0
      rw [← hw₀]; calc w * u * y = w * (y * u) := by ring
        _ = 0 := by rw [hy, mul_zero]
    rw [← hQ_eq_ker] at hy'
    obtain ⟨y', hy'⟩ := hy'
    exact ⟨y', hy'.symm⟩
  · intro y hy
    have hy' : y ∈ LinearMap.ker mulQ := by
      change q * y = 0; rw [mul_comm, hy]
    rw [← hW₀_eq_ker] at hy'
    obtain ⟨y', hy'⟩ := hy'
    refine ⟨w * y', ?_⟩
    calc
      y = w₀ * y' := hy'.symm
      _ = (w * u) * y' := by rw [← hw₀]
      _ = u * (w * y') := by ring

private theorem exists_periodic_ann_of_addSubgroup {K G : Type*} [CommRing K]
    [AddCommGroup G] [Finite G] (H : AddSubgroup G)
    {uH qH : AddMonoidAlgebra K H}
    (hqu : qH * uH = 0) (hqq : qH * qH = qH ∨ qH * qH = 0)
    (hAnn_u : ∀ y : AddMonoidAlgebra K H, y * uH = 0 → ∃ y', y = qH * y')
    (hAnn_q : ∀ y : AddMonoidAlgebra K H, y * qH = 0 → ∃ y', y = uH * y') :
    let emb : AddMonoidAlgebra K H →+* AddMonoidAlgebra K G :=
      AddMonoidAlgebra.mapDomainRingHom K H.subtype
    emb qH * emb uH = 0 ∧
    (emb qH * emb qH = emb qH ∨ emb qH * emb qH = 0) ∧
    (∀ y : AddMonoidAlgebra K G, y * emb uH = 0 → ∃ y', y = emb qH * y') ∧
    (∀ y : AddMonoidAlgebra K G, y * emb qH = 0 → ∃ y', y = emb uH * y') := by
  classical
  have := Fintype.ofFinite G
  intro emb
  have h1 : emb qH * emb uH = 0 := by rw [← map_mul, hqu, map_zero]
  have h2 : emb qH * emb qH = emb qH ∨ emb qH * emb qH = 0 := by
    rcases hqq with h | h
    · left; rw [← map_mul, h]
    · right; rw [← map_mul, h, map_zero]
  let rep : G ⧸ H → G := fun c => Quotient.out c
  have hrep_mk : ∀ c : G ⧸ H, (QuotientAddGroup.mk (rep c) : G ⧸ H) = c := fun c =>
    Quotient.out_eq c
  have hcoset_mem : ∀ g : G, g - rep (QuotientAddGroup.mk g : G ⧸ H) ∈ H := fun g => by
    have hq : (QuotientAddGroup.mk (rep (QuotientAddGroup.mk g : G ⧸ H)) : G ⧸ H) =
        QuotientAddGroup.mk g := hrep_mk _
    have := QuotientAddGroup.eq.1 hq
    simpa [sub_eq_add_neg, add_comm] using this
  let slice : AddMonoidAlgebra K G → (G ⧸ H) → AddMonoidAlgebra K H := fun y c =>
    ∑ h : H, AddMonoidAlgebra.single h (y.coeff (h.val + rep c))
  have hslice_coeff : ∀ (y : AddMonoidAlgebra K G) (c : G ⧸ H) (h : H),
      (slice y c).coeff h = y.coeff (h.val + rep c) := fun y c h => by
    dsimp only [slice]
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single h]
    · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    · intro h' _ hh'; rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hh'.symm]
    · simp
  have hdecomp : ∀ y : AddMonoidAlgebra K G,
      y = ∑ c : G ⧸ H, AddMonoidAlgebra.single (rep c) (1 : K) * emb (slice y c) := fun y => by
    have hemb_single : ∀ (h : H) (k : K),
        emb (AddMonoidAlgebra.single h k) = AddMonoidAlgebra.single h.val k := fun h k => by
      simp [emb, AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
    ext g
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    let c0 : G ⧸ H := QuotientAddGroup.mk g
    let h0 : H := ⟨g - rep c0, hcoset_mem g⟩
    have hterm : ∀ c : G ⧸ H,
        (AddMonoidAlgebra.single (rep c) (1 : K) * emb (slice y c)).coeff g =
          ∑ h : H, (AddMonoidAlgebra.single (rep c + h.val) (y.coeff (h.val + rep c))).coeff g :=
      fun c => by
        dsimp only [slice]
        rw [map_sum, Finset.mul_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [hemb_single, AddMonoidAlgebra.single_mul_single, one_mul]
    simp_rw [hterm]
    rw [Finset.sum_eq_single c0]
    · rw [Finset.sum_eq_single h0]
      · have hsum0 : rep c0 + h0.val = g := by dsimp only [h0]; abel
        have hsum1 : h0.val + rep c0 = g := by dsimp only [h0]; abel
        rw [hsum0, hsum1, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
      · intro h _ hh
        have hne : g ≠ rep c0 + h.val := by
          intro heq
          apply hh
          apply Subtype.ext
          dsimp only [h0]
          rw [heq]; abel
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne]
      · simp
    · intro c _ hc
      refine Finset.sum_eq_zero fun h _ => ?_
      have hne : g ≠ rep c + h.val := by
        intro heq
        apply hc
        have hm : (QuotientAddGroup.mk g : G ⧸ H) = QuotientAddGroup.mk (rep c + h.val) :=
          congrArg QuotientAddGroup.mk heq
        have hzero : (QuotientAddGroup.mk h.val : G ⧸ H) = 0 :=
          (QuotientAddGroup.eq_zero_iff h.val).2 h.property
        have : c0 = c := by
          dsimp only [c0]
          rw [hm]
          change QuotientAddGroup.mk' H (rep c + h.val) = c
          rw [map_add]
          change (QuotientAddGroup.mk (rep c) : G ⧸ H) + QuotientAddGroup.mk h.val = c
          rw [hrep_mk c, hzero, add_zero]
        exact this.symm
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne]
    · simp
  have hslice_mul : ∀ (y : AddMonoidAlgebra K G) (a : AddMonoidAlgebra K H) (c : G ⧸ H),
      slice (y * emb a) c = slice y c * a := fun y a c => by
    have h1 := hdecomp y
    have h2 : y * emb a =
        ∑ c' : G ⧸ H, AddMonoidAlgebra.single (rep c') (1 : K) * emb (slice y c' * a) := by
      conv_lhs => rw [h1]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c' _ => ?_
      rw [mul_assoc, ← map_mul]
    have huniq : ∀ (F : G ⧸ H → AddMonoidAlgebra K H) (c' : G ⧸ H),
        slice (∑ d : G ⧸ H, AddMonoidAlgebra.single (rep d) (1 : K) * emb (F d)) c' = F c' := by
      intro F c'
      have hemb_single : ∀ (h : H) (k : K),
          emb (AddMonoidAlgebra.single h k) = AddMonoidAlgebra.single h.val k := fun h k => by
        simp [emb, AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
      ext h
      rw [hslice_coeff, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      have hterm : ∀ d : G ⧸ H,
          (AddMonoidAlgebra.single (rep d) (1 : K) * emb (F d)).coeff (h.val + rep c') =
            ∑ h' : H, (AddMonoidAlgebra.single (rep d + h'.val) ((F d).coeff h')).coeff
              (h.val + rep c') := fun d => by
        have hF : F d = ∑ h' : H, AddMonoidAlgebra.single h' ((F d).coeff h') := by
          have hs := AddMonoidAlgebra.sum_coeff_single (F d)
          rw [Finsupp.sum_fintype _ _ (fun _ => by simp)] at hs
          exact hs.symm
        conv_lhs => rw [hF, map_sum, Finset.mul_sum]
        rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
        refine Finset.sum_congr rfl fun h' _ => ?_
        rw [hemb_single, AddMonoidAlgebra.single_mul_single, one_mul]
      simp_rw [hterm]
      rw [Finset.sum_eq_single c']
      · rw [Finset.sum_eq_single h]
        · rw [add_comm (rep c') h.val, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
        · intro h' _ hh'
          have hne : h.val + rep c' ≠ rep c' + h'.val := fun heq => hh' (Subtype.ext (by
            have : h'.val = h.val := add_left_cancel (by rw [← heq, add_comm])
            exact this))
          rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne]
        · simp
      · intro d _ hd
        refine Finset.sum_eq_zero fun h' _ => ?_
        have hne : h.val + rep c' ≠ rep d + h'.val := by
          intro heq
          apply hd
          have hm := congrArg (QuotientAddGroup.mk' H) heq
          rw [map_add, map_add] at hm
          have hz1 : QuotientAddGroup.mk' H h.val = 0 :=
            (QuotientAddGroup.eq_zero_iff _).2 h.property
          have hz2 : QuotientAddGroup.mk' H h'.val = 0 :=
            (QuotientAddGroup.eq_zero_iff _).2 h'.property
          rw [hz1, hz2, zero_add, add_zero] at hm
          change (QuotientAddGroup.mk (rep c') : G ⧸ H) = QuotientAddGroup.mk (rep d) at hm
          rw [hrep_mk c', hrep_mk d] at hm
          exact hm.symm
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne]
      · simp
    rw [h2, huniq (fun c' => slice y c' * a) c]
  refine ⟨h1, h2, ?_, ?_⟩
  · intro y hy
    have hsol : ∀ c : G ⧸ H, ∃ s : AddMonoidAlgebra K H, slice y c = qH * s := fun c => by
      apply hAnn_u (slice y c)
      rw [← hslice_mul, hy]
      ext h; rw [hslice_coeff]; simp
    choose s hs using hsol
    refine ⟨∑ c : G ⧸ H, AddMonoidAlgebra.single (rep c) (1 : K) * emb (s c), ?_⟩
    conv_lhs => rw [hdecomp y]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hs c, map_mul]; ring
  · intro y hy
    have hsol : ∀ c : G ⧸ H, ∃ s : AddMonoidAlgebra K H, slice y c = uH * s := fun c => by
      apply hAnn_q (slice y c)
      rw [← hslice_mul, hy]
      ext h; rw [hslice_coeff]; simp
    choose s hs using hsol
    refine ⟨∑ c : G ⧸ H, AddMonoidAlgebra.single (rep c) (1 : K) * emb (s c), ?_⟩
    conv_lhs => rw [hdecomp y]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hs c, map_mul]; ring

private theorem exists_periodic_ann_of_twoGen_lin {K : Type*} [Field K] (h2K : (2 : K) = 0)
    (a b : ℕ) {s t : Pab a b}
    (hgen : ∀ h : Pab a b, ∃ n₁ n₂ : ℕ, h = n₁ • s + n₂ • t)
    {α β : K} (hα : α ≠ 0) (hβ : β ≠ 0) (hαβ : 1 + α + β = 0)
    (hne0 : (1 : AddMonoidAlgebra K (Pab a b)) +
      AddMonoidAlgebra.single s α + AddMonoidAlgebra.single t β ≠ 0) :
    ∃ q : AddMonoidAlgebra K (Pab a b),
      q * (1 + AddMonoidAlgebra.single s α + AddMonoidAlgebra.single t β) = 0 ∧ q * q = 0 ∧
      (∀ y, y * (1 + AddMonoidAlgebra.single s α + AddMonoidAlgebra.single t β) = 0 →
        ∃ y', y = q * y') ∧
      (∀ y, y * q = 0 →
        ∃ y', y = (1 + AddMonoidAlgebra.single s α + AddMonoidAlgebra.single t β) * y') := by
  let : NeZero (2 ^ a) := ⟨by positivity⟩
  let : NeZero (2 ^ b) := ⟨by positivity⟩
  let u : AddMonoidAlgebra K (Pab a b) :=
    1 + AddMonoidAlgebra.single s α + AddMonoidAlgebra.single t β
  have haug : augHom u = 0 := by
    dsimp only [u]; rw [map_add, map_add, map_one, augHom_single, augHom_single, hαβ]
  have hsum_αβ : α + β = 1 := by
    apply eq_of_add_eq_zero_of_two_eq_zero h2K
    calc (α + β) + 1 = 1 + α + β := by ring
      _ = 0 := hαβ
  by_cases ha0 : a = 0
  · have hbpos : 1 ≤ b := by
      by_contra hlt
      have hb0 : b = 0 := by omega
      apply hne0
      have ha1 : 2 ^ a = 1 := by rw [ha0]; rfl
      have hb1 : 2 ^ b = 1 := by rw [hb0]; rfl
      have hs0 : s = 0 := Prod.ext
        ((ZMod.val_eq_zero s.1).1 (by have := s.1.val_lt; omega))
        ((ZMod.val_eq_zero s.2).1 (by have := s.2.val_lt; omega))
      have ht0 : t = 0 := Prod.ext
        ((ZMod.val_eq_zero t.1).1 (by have := t.1.val_lt; omega))
        ((ZMod.val_eq_zero t.2).1 (by have := t.2.val_lt; omega))
      rw [hs0, ht0, AddMonoidAlgebra.one_def, ← AddMonoidAlgebra.single_add,
        ← AddMonoidAlgebra.single_add, hαβ]
      simp
    let eSwap : Pab b a ≃+ Pab a b := AddEquiv.prodComm
    let eqR : AddMonoidAlgebra K (Pab b a) ≃+* AddMonoidAlgebra K (Pab a b) :=
      (AddMonoidAlgebra.domCongr K K eSwap).toRingEquiv
    let u' : AddMonoidAlgebra K (Pab b a) :=
      1 + AddMonoidAlgebra.single (s.2, s.1) α + AddMonoidAlgebra.single (t.2, t.1) β
    have heq_u : eqR u' = u := by
      dsimp only [eqR, u', u]
      rw [map_add, map_add, map_one, domCongr_single,
        domCongr_single]
      rfl
    have haug' : augHom u' = 0 := by
      dsimp only [u']; rw [map_add, map_add, map_one, augHom_single, augHom_single, hαβ]
    have hlin' : lin1 b a u' ≠ 0 := by
      have hodd : s.2.val % 2 = 1 ∨ t.2.val % 2 = 1 := by
        obtain ⟨n₁, n₂, h1⟩ := hgen ((0 : ZMod (2 ^ a)), (1 : ZMod (2 ^ b)))
        have h2 := congrArg Prod.snd h1
        have hgt : 1 < 2 ^ b := by
          calc 1 < 2 ^ 1 := by norm_num
            _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hbpos
        have : Fact (1 < 2 ^ b) := ⟨hgt⟩
        have hval := congrArg (fun z : ZMod (2 ^ b) => z.val % 2) h2
        have h2dvd : 2 ∣ 2 ^ b := dvd_pow_self 2 (by omega)
        have hmul_mod : ∀ (n : ℕ) (z : ZMod (2 ^ b)), (n • z).val % 2 = (n * z.val) % 2 :=
          fun n z => by
            rw [nsmul_eq_mul, ZMod.val_mul, ZMod.val_natCast,
              Nat.mod_mod_of_dvd _ h2dvd, Nat.mul_mod, Nat.mod_mod_of_dvd _ h2dvd, ← Nat.mul_mod]
        have hadd_mod : ∀ x y : ZMod (2 ^ b), (x + y).val % 2 = (x.val + y.val) % 2 :=
          fun x y => by rw [ZMod.val_add]; exact Nat.mod_mod_of_dvd _ h2dvd
        change (1 : ZMod (2 ^ b)).val % 2 = (n₁ • s.2 + n₂ • t.2).val % 2 at hval
        rw [ZMod.val_one, hadd_mod, Nat.add_mod, hmul_mod, hmul_mod, ← Nat.add_mod] at hval
        by_contra hboth
        push Not at hboth
        have hs2 : s.2.val % 2 = 0 := by omega
        have ht2 : t.2.val % 2 = 0 := by omega
        have h0 : (n₁ * s.2.val + n₂ * t.2.val) % 2 = 0 := by
          rw [Nat.add_mod, Nat.mul_mod n₁, Nat.mul_mod n₂, hs2, ht2]; simp
        omega
      dsimp only [u']
      rw [lin1_add, lin1_add, lin1_one, zero_add, lin1_single, lin1_single]
      rcases hodd with hs1 | ht1
      · by_cases ht1' : t.2.val % 2 = 1
        · simp [hs1, ht1', hsum_αβ]
        · simp [hs1, ht1', hα]
      · by_cases hs1' : s.2.val % 2 = 1
        · simp [hs1', ht1, hsum_αβ]
        · simp [hs1', ht1, hβ]
    obtain ⟨q', hq'u, hq'q, hA1, hA2⟩ :=
      exists_periodic_ann_of_lin1_ne_zero h2K hbpos haug' hlin'
    refine ⟨eqR q', ?_, ?_, ?_, ?_⟩
    · change eqR q' * u = 0
      rw [← heq_u, ← map_mul, hq'u, map_zero]
    · rw [← map_mul, hq'q, map_zero]
    · intro y hy
      have hy' : eqR.symm y * u' = 0 := by
        apply eqR.injective
        rw [map_mul, eqR.apply_symm_apply, heq_u, map_zero]; exact hy
      obtain ⟨r, hr⟩ := hA1 _ hy'
      refine ⟨eqR r, ?_⟩
      calc y = eqR (eqR.symm y) := (eqR.apply_symm_apply y).symm
        _ = eqR (q' * r) := by rw [hr]
        _ = eqR q' * eqR r := map_mul _ _ _
    · intro y hy
      have hy' : eqR.symm y * q' = 0 := by
        apply eqR.injective
        rw [map_mul, eqR.apply_symm_apply, map_zero]; exact hy
      obtain ⟨r, hr⟩ := hA2 _ hy'
      refine ⟨eqR r, ?_⟩
      calc y = eqR (eqR.symm y) := (eqR.apply_symm_apply y).symm
        _ = eqR (u' * r) := by rw [hr]
        _ = u * eqR r := by rw [map_mul, heq_u]
  · have hapos : 1 ≤ a := by omega
    by_cases hlin1 : lin1 a b u ≠ 0
    · exact exists_periodic_ann_of_lin1_ne_zero h2K hapos haug hlin1
    · push Not at hlin1
      have h2dvd_a : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
      have hgt_a : 1 < 2 ^ a := by
        calc 1 < 2 ^ 1 := by norm_num
          _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) hapos
      have : Fact (1 < 2 ^ a) := ⟨hgt_a⟩
      have hodd_a : s.1.val % 2 = 1 ∨ t.1.val % 2 = 1 := by
        obtain ⟨n₁, n₂, h1⟩ := hgen ((1 : ZMod (2 ^ a)), (0 : ZMod (2 ^ b)))
        have h2 := congrArg Prod.fst h1
        have hval := congrArg (fun z : ZMod (2 ^ a) => z.val % 2) h2
        have hmul_mod : ∀ (n : ℕ) (z : ZMod (2 ^ a)), (n • z).val % 2 = (n * z.val) % 2 :=
          fun n z => by
            rw [nsmul_eq_mul, ZMod.val_mul, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h2dvd_a,
              Nat.mul_mod, Nat.mod_mod_of_dvd _ h2dvd_a, ← Nat.mul_mod]
        have hadd_mod : ∀ x y : ZMod (2 ^ a), (x + y).val % 2 = (x.val + y.val) % 2 :=
          fun x y => by rw [ZMod.val_add]; exact Nat.mod_mod_of_dvd _ h2dvd_a
        change (1 : ZMod (2 ^ a)).val % 2 = (n₁ • s.1 + n₂ • t.1).val % 2 at hval
        rw [ZMod.val_one, hadd_mod, Nat.add_mod, hmul_mod, hmul_mod, ← Nat.add_mod] at hval
        by_contra hboth
        push Not at hboth
        have hs1 : s.1.val % 2 = 0 := by omega
        have ht1 : t.1.val % 2 = 0 := by omega
        have h0 : (n₁ * s.1.val + n₂ * t.1.val) % 2 = 0 := by
          rw [Nat.add_mod, Nat.mul_mod n₁, Nat.mul_mod n₂, hs1, ht1]; simp
        omega
      exfalso
      dsimp only [u] at hlin1
      rw [lin1_add, lin1_add, lin1_one, zero_add, lin1_single, lin1_single] at hlin1
      rcases hodd_a with hs1 | ht1
      · by_cases ht1' : t.1.val % 2 = 1
        · simp [hs1, ht1', hsum_αβ] at hlin1
        · simp [hs1, ht1', hα] at hlin1
      · by_cases hs1' : s.1.val % 2 = 1
        · simp [hs1', ht1, hsum_αβ] at hlin1
        · simp [hs1', ht1, hβ] at hlin1

/-- A `2`-periodic annihilator pair is carried along a ring isomorphism. -/
private theorem exists_periodic_ann_map {R S : Type*} [CommRing R] [CommRing S] (f : R ≃+* S)
    {u : R} {v : S} (hv : f u = v)
    (h : ∃ q : R, q * u = 0 ∧ (q * q = q ∨ q * q = 0) ∧
      (∀ y, y * u = 0 → ∃ y', y = q * y') ∧ (∀ y, y * q = 0 → ∃ y', y = u * y')) :
    ∃ q : S, q * v = 0 ∧ (q * q = q ∨ q * q = 0) ∧
      (∀ y, y * v = 0 → ∃ y', y = q * y') ∧ (∀ y, y * q = 0 → ∃ y', y = v * y') := by
  obtain ⟨q, hqu, hqq, hu, hq⟩ := h
  subst hv
  have key : ∀ (x z : R), (∀ y, y * x = 0 → ∃ y', y = z * y') →
      ∀ y : S, y * f x = 0 → ∃ y', y = f z * y' := fun x z hxz y hy => by
    obtain ⟨r, hr⟩ := hxz (f.symm y) (f.injective (by simpa using hy))
    exact ⟨f r, by rw [← map_mul, ← hr, f.apply_symm_apply]⟩
  refine ⟨f q, by rw [← map_mul, hqu, map_zero], ?_, key u q hu, key q u hq⟩
  rcases hqq with h | h
  · exact Or.inl (by rw [← map_mul, h])
  · exact Or.inr (by rw [← map_mul, h, map_zero])

/-- If `1 ∈ ℤ/2^a` is a multiple of `x`, then `x` is odd. -/
private theorem val_mod_two_eq_one_of_nsmul_eq_one {a n : ℕ} (ha : 1 ≤ a) {x : ZMod (2 ^ a)}
    (h : (1 : ZMod (2 ^ a)) = n • x) : x.val % 2 = 1 := by
  have : Fact (1 < 2 ^ a) := ⟨Nat.one_lt_two_pow (by omega)⟩
  have h2dvd : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
  have hval := congrArg (fun z : ZMod (2 ^ a) => z.val % 2) h
  change (1 : ZMod (2 ^ a)).val % 2 = (n • x).val % 2 at hval
  rw [ZMod.val_one, nsmul_eq_mul, ZMod.val_mul, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h2dvd,
    Nat.mul_mod, Nat.mod_mod_of_dvd _ h2dvd, ← Nat.mul_mod] at hval
  by_contra h0
  have hs : x.val % 2 = 0 := by omega
  have : (n * x.val) % 2 = 0 := by rw [Nat.mul_mod, hs]; simp
  omega

private theorem exists_periodic_ann_oneAdd_twoGroup {K G₂ : Type*} [Field K] (h2K : (2 : K) = 0)
    [AddCommGroup G₂] [Finite G₂] {e : ℕ}
    (hexp : ∀ g : G₂, (2 ^ e) • g = 0) {g : G₂} (hg : g ≠ 0) :
    let u : AddMonoidAlgebra K G₂ := 1 + AddMonoidAlgebra.single g (1 : K)
    ∃ q : AddMonoidAlgebra K G₂,
      q * u = 0 ∧ (q * q = q ∨ q * q = 0) ∧
      (∀ y, y * u = 0 → ∃ y', y = q * y') ∧
      (∀ y, y * q = 0 → ∃ y', y = u * y') := by
  classical
  have := Fintype.ofFinite G₂
  intro u
  have hu0 : u ≠ 0 := by
    intro h0
    have hc := congrArg (fun r : AddMonoidAlgebra K G₂ => r.coeff 0) h0
    dsimp only [u] at hc
    change (1 : AddMonoidAlgebra K G₂).coeff 0 +
      (AddMonoidAlgebra.single g (1 : K)).coeff 0 = 0 at hc
    rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Ne.symm hg), add_zero] at hc
    exact one_ne_zero hc
  let H : AddSubgroup G₂ := AddSubgroup.zmultiples g
  let gH : H := ⟨g, AddSubgroup.mem_zmultiples g⟩
  have hexpH : ∀ h : H, (2 ^ e) • h = 0 := fun h =>
    Subtype.ext (by change (2 ^ e) • h.val = 0; exact hexp h.val)
  have hgenH : ∀ h : H, ∃ n₁ n₂ : ℕ, h = n₁ • gH + n₂ • (0 : H) := by
    rintro ⟨x, hx⟩
    obtain ⟨z, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hx
    refine ⟨(z % ((2 ^ e : ℕ) : ℤ)).toNat, 0, Subtype.ext ?_⟩
    simp only [zero_nsmul, add_zero]
    exact (zsmul_eq_nat_emod_nsmul (Nat.pow_pos (by omega)) (hexp g) z).symm
  obtain ⟨a', b', ⟨eH⟩⟩ := exists_addEquiv_zmod_prod_of_twoGen_twoGroup hexpH hgenH
  let eqR : AddMonoidAlgebra K (Pab a' b') ≃+* AddMonoidAlgebra K H :=
    (AddMonoidAlgebra.domCongr K K eH).toRingEquiv
  let uH : AddMonoidAlgebra K H := 1 + AddMonoidAlgebra.single gH (1 : K)
  have hemb : AddMonoidAlgebra.mapDomainRingHom K H.subtype uH = u := by
    dsimp only [uH, u]
    rw [map_add, map_one]
    simp [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single, gH]
  let s' : Pab a' b' := eH.symm gH
  have hgen' : ∀ p : Pab a' b',
      ∃ n₁ n₂ : ℕ, p = n₁ • s' + n₂ • (0 : Pab a' b') := by
    intro p
    obtain ⟨n₁, n₂, hn⟩ := hgenH (eH p)
    refine ⟨n₁, n₂, ?_⟩
    apply eH.injective
    rw [map_add, map_nsmul, map_nsmul, map_zero, eH.apply_symm_apply]; exact hn
  let u' : AddMonoidAlgebra K (Pab a' b') := 1 + AddMonoidAlgebra.single s' (1 : K)
  have heq_u : eqR u' = uH := by
    dsimp only [eqR, u', uH]
    rw [map_add, map_one, domCongr_single, eH.apply_symm_apply]
  let : NeZero (2 ^ a') := ⟨by positivity⟩
  let : NeZero (2 ^ b') := ⟨by positivity⟩
  have haug' : augHom u' = 0 := by
    dsimp only [u']; rw [map_add, map_one, augHom_single, one_add_one_eq_two, h2K]
  have hne' : u' ≠ 0 := by
    intro h0
    have huH0 : uH = 0 := by rw [← heq_u, h0, map_zero]
    exact hu0 (by rw [← hemb, huH0, map_zero])
  have hqH : ∃ qH : AddMonoidAlgebra K H,
      qH * uH = 0 ∧ (qH * qH = qH ∨ qH * qH = 0) ∧
      (∀ y, y * uH = 0 → ∃ y', y = qH * y') ∧
      (∀ y, y * qH = 0 → ∃ y', y = uH * y') := by
    by_cases ha' : a' = 0
    · have hb1 : 1 ≤ b' := by
        by_contra hlt
        have hb0 : b' = 0 := by omega
        apply hne'
        have ha1 : 2 ^ a' = 1 := by rw [ha']; rfl
        have hb1' : 2 ^ b' = 1 := by rw [hb0]; rfl
        have hs'0 : s' = 0 := Prod.ext
          ((ZMod.val_eq_zero s'.1).1 (by have := s'.1.val_lt; omega))
          ((ZMod.val_eq_zero s'.2).1 (by have := s'.2.val_lt; omega))
        dsimp only [u']
        rw [hs'0, AddMonoidAlgebra.one_def, ← AddMonoidAlgebra.single_add,
          one_add_one_eq_two, h2K]
        simp
      have hodd : s'.2.val % 2 = 1 := by
        obtain ⟨n₁, _, h1⟩ := hgen' ((0 : ZMod (2 ^ a')), (1 : ZMod (2 ^ b')))
        simp only [nsmul_zero, add_zero] at h1
        exact val_mod_two_eq_one_of_nsmul_eq_one hb1 (congrArg Prod.snd h1)
      let eSwap : Pab b' a' ≃+ Pab a' b' := AddEquiv.prodComm
      let eqSwap : AddMonoidAlgebra K (Pab b' a') ≃+* AddMonoidAlgebra K H :=
        (AddMonoidAlgebra.domCongr K K eSwap).toRingEquiv.trans eqR
      let u'' : AddMonoidAlgebra K (Pab b' a') :=
        1 + AddMonoidAlgebra.single (s'.2, s'.1) (1 : K)
      have heq_u'' : eqSwap u'' = uH := by
        rw [← heq_u]
        change eqR ((AddMonoidAlgebra.domCongr K K eSwap).toRingEquiv u'') = eqR u'
        congr 1
        dsimp only [u'', u']
        rw [map_add, map_one, domCongr_single]
        rfl
      have haug'' : augHom u'' = 0 := by
        dsimp only [u'']; rw [map_add, map_one, augHom_single, one_add_one_eq_two, h2K]
      have hlin2 : lin1 b' a' u'' ≠ 0 := by
        dsimp only [u'']; rw [lin1_add, lin1_one, zero_add, lin1_single]; simp [hodd]
      obtain ⟨q'', hq''u, hq''q, hA1, hA2⟩ :=
        exists_periodic_ann_of_lin1_ne_zero h2K hb1 haug'' hlin2
      exact exists_periodic_ann_map eqSwap heq_u'' ⟨q'', hq''u, Or.inr hq''q, hA1, hA2⟩
    · have ha1 : 1 ≤ a' := by omega
      have hodd : s'.1.val % 2 = 1 := by
        obtain ⟨n₁, _, h1⟩ := hgen' ((1 : ZMod (2 ^ a')), (0 : ZMod (2 ^ b')))
        simp only [nsmul_zero, add_zero] at h1
        exact val_mod_two_eq_one_of_nsmul_eq_one ha1 (congrArg Prod.fst h1)
      have hlin1 : lin1 a' b' u' ≠ 0 := by
        dsimp only [u']; rw [lin1_add, lin1_one, zero_add, lin1_single]; simp [hodd]
      obtain ⟨q', hq'u, hq'q, hA1, hA2⟩ :=
        exists_periodic_ann_of_lin1_ne_zero h2K ha1 haug' hlin1
      exact exists_periodic_ann_map eqR heq_u ⟨q', hq'u, Or.inr hq'q, hA1, hA2⟩
  obtain ⟨qH, h1, h2, h3, h4⟩ := hqH
  have hlift := exists_periodic_ann_of_addSubgroup H h1 h2 h3 h4
  dsimp only at hlift
  rw [hemb] at hlift
  exact ⟨AddMonoidAlgebra.mapDomainRingHom K H.subtype qH, hlift⟩

/-- 3-term 2-periodic annihilator theorem over characteristic-2 fields:
for any characteristic-2 field `K`, any finite abelian 2-group `G₂`, any `s, t : G₂`, and any
`α, β : K`, the 3-term element `u = 1 + α δ_s + β δ_t ∈ K[G₂]` admits `q ∈ K[G₂]` with
`q * u = 0`, `q * q = q ∨ q * q = 0`, `Ann(u) = (q)`, and `Ann(q) = (u)`. -/
theorem exists_periodic_ann_threeTerm_twoGroup {K G₂ : Type*} [Field K] (h2K : (2 : K) = 0)
    [AddCommGroup G₂] [Finite G₂] {e : ℕ}
    (hexp : ∀ g : G₂, (2 ^ e) • g = 0) (s t : G₂) (α β : K) :
    let u : AddMonoidAlgebra K G₂ :=
      1 + AddMonoidAlgebra.single s α + AddMonoidAlgebra.single t β
    ∃ q : AddMonoidAlgebra K G₂,
      q * u = 0 ∧ (q * q = q ∨ q * q = 0) ∧
      (∀ y, y * u = 0 → ∃ y', y = q * y') ∧
      (∀ y, y * q = 0 → ∃ y', y = u * y') := by
  classical
  have := Fintype.ofFinite G₂
  intro u
  by_cases haug : augHom u ≠ 0
  · obtain ⟨ui, hui⟩ := isUnit_iff_exists_inv.1 (isUnit_of_augK_ne_zero h2K hexp haug)
    refine ⟨0, zero_mul u, Or.inr (mul_zero 0), ?_, ?_⟩
    · intro y hy
      refine ⟨0, ?_⟩
      grind
    · intro y _
      exact ⟨ui * y, by calc y = (u * ui) * y := by rw [hui, one_mul]
        _ = u * (ui * y) := by ring⟩
  · push Not at haug
    by_cases hu0 : u = 0
    · refine ⟨1, by rw [hu0, mul_zero], Or.inl (mul_one 1),
        fun y _ => ⟨y, (one_mul y).symm⟩,
        fun y hy => ⟨0, by rw [mul_one] at hy; rw [hy, mul_zero]⟩⟩
    · have hαβ : 1 + α + β = 0 := by
        dsimp only [u] at haug
        rwa [map_add, map_add, map_one, augHom_single, augHom_single] at haug
      by_cases hα0 : α = 0
      · have hβ1 : β = 1 := by
          rw [hα0, add_zero] at hαβ
          exact (eq_of_add_eq_zero_of_two_eq_zero h2K hαβ).symm
        have hu_eq : u = 1 + AddMonoidAlgebra.single t (1 : K) := by
          dsimp only [u]; rw [hα0, hβ1]; simp
        have ht0 : t ≠ 0 := fun h => hu0 (by
          rw [hu_eq, h, AddMonoidAlgebra.one_def, ← AddMonoidAlgebra.single_add,
            one_add_one_eq_two, h2K]; simp)
        rw [hu_eq]
        exact exists_periodic_ann_oneAdd_twoGroup h2K hexp ht0
      · by_cases hβ0 : β = 0
        · have hα1 : α = 1 := by
            rw [hβ0, add_zero] at hαβ
            exact (eq_of_add_eq_zero_of_two_eq_zero h2K hαβ).symm
          have hu_eq : u = 1 + AddMonoidAlgebra.single s (1 : K) := by
            dsimp only [u]; rw [hα1, hβ0]; simp
          have hs0 : s ≠ 0 := fun h => hu0 (by
            rw [hu_eq, h, AddMonoidAlgebra.one_def, ← AddMonoidAlgebra.single_add,
              one_add_one_eq_two, h2K]; simp)
          rw [hu_eq]
          exact exists_periodic_ann_oneAdd_twoGroup h2K hexp hs0
        · let H : AddSubgroup G₂ := AddSubgroup.zmultiples s ⊔ AddSubgroup.zmultiples t
          let sH : H := ⟨s, (le_sup_left : AddSubgroup.zmultiples s ≤ H)
            (AddSubgroup.mem_zmultiples s)⟩
          let tH : H := ⟨t, (le_sup_right : AddSubgroup.zmultiples t ≤ H)
            (AddSubgroup.mem_zmultiples t)⟩
          have hexpH : ∀ h : H, (2 ^ e) • h = 0 := fun h =>
            Subtype.ext (by change (2 ^ e) • h.val = 0; exact hexp h.val)
          have hgenH : ∀ h : H, ∃ n₁ n₂ : ℕ, h = n₁ • sH + n₂ • tH := by
            rintro ⟨x, hx⟩
            obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := AddSubgroup.mem_sup.1 hx
            obtain ⟨z₁, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hx₁
            obtain ⟨z₂, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hx₂
            refine ⟨(z₁ % ((2 ^ e : ℕ) : ℤ)).toNat, (z₂ % ((2 ^ e : ℕ) : ℤ)).toNat,
              Subtype.ext ?_⟩
            change z₁ • s + z₂ • t =
              (z₁ % ((2 ^ e : ℕ) : ℤ)).toNat • s +
              (z₂ % ((2 ^ e : ℕ) : ℤ)).toNat • t
            rw [zsmul_eq_nat_emod_nsmul (Nat.pow_pos (by omega)) (hexp s) z₁,
              zsmul_eq_nat_emod_nsmul (Nat.pow_pos (by omega)) (hexp t) z₂]
          obtain ⟨a, b, ⟨eH⟩⟩ := exists_addEquiv_zmod_prod_of_twoGen_twoGroup hexpH hgenH
          let eqR : AddMonoidAlgebra K (Pab a b) ≃+* AddMonoidAlgebra K H :=
            (AddMonoidAlgebra.domCongr K K eH).toRingEquiv
          let uH : AddMonoidAlgebra K H :=
            1 + AddMonoidAlgebra.single sH α + AddMonoidAlgebra.single tH β
          have hemb : AddMonoidAlgebra.mapDomainRingHom K H.subtype uH = u := by
            dsimp only [uH, u]
            rw [map_add, map_add, map_one]
            simp [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single,
              sH, tH]
          let s' : Pab a b := eH.symm sH
          let t' : Pab a b := eH.symm tH
          have hgen' : ∀ p : Pab a b, ∃ n₁ n₂ : ℕ, p = n₁ • s' + n₂ • t' := by
            intro p
            obtain ⟨n₁, n₂, hn⟩ := hgenH (eH p)
            refine ⟨n₁, n₂, ?_⟩
            apply eH.injective
            rw [map_add, map_nsmul, map_nsmul, eH.apply_symm_apply, eH.apply_symm_apply]; exact hn
          let u' : AddMonoidAlgebra K (Pab a b) :=
            1 + AddMonoidAlgebra.single s' α + AddMonoidAlgebra.single t' β
          have heq_u : eqR u' = uH := by
            dsimp only [eqR, u', uH]
            rw [map_add, map_add, map_one, domCongr_single,
              domCongr_single,
              eH.apply_symm_apply, eH.apply_symm_apply]
          have hne' : u' ≠ 0 := fun h0 =>
            hu0 (by rw [← hemb, ← heq_u, h0, map_zero, map_zero])
          obtain ⟨q', hq'u, hq'q, hA1, hA2⟩ :=
            exists_periodic_ann_of_twoGen_lin h2K a b hgen' hα0 hβ0 hαβ hne'
          have h1 : eqR q' * uH = 0 := by rw [← heq_u, ← map_mul, hq'u, map_zero]
          have h2 : eqR q' * eqR q' = eqR q' ∨ eqR q' * eqR q' = 0 :=
            Or.inr (by rw [← map_mul, hq'q, map_zero])
          have h3 : ∀ y : AddMonoidAlgebra K H, y * uH = 0 → ∃ y', y = eqR q' * y' := by
            intro y hy
            have hy' : eqR.symm y * u' = 0 := by
              apply eqR.injective; rw [map_mul, eqR.apply_symm_apply, heq_u, map_zero]; exact hy
            obtain ⟨r, hr⟩ := hA1 _ hy'
            exact ⟨eqR r, by calc y = eqR (eqR.symm y) := (eqR.apply_symm_apply y).symm
              _ = eqR (q' * r) := by rw [hr]
              _ = eqR q' * eqR r := map_mul _ _ _⟩
          have h4 : ∀ y : AddMonoidAlgebra K H, y * eqR q' = 0 → ∃ y', y = uH * y' := by
            intro y hy
            have hy' : eqR.symm y * q' = 0 := by
              apply eqR.injective; rw [map_mul, eqR.apply_symm_apply, map_zero]; exact hy
            obtain ⟨r, hr⟩ := hA2 _ hy'
            exact ⟨eqR r, by calc y = eqR (eqR.symm y) := (eqR.apply_symm_apply y).symm
              _ = eqR (u' * r) := by rw [hr]
              _ = uH * eqR r := by rw [map_mul, heq_u]⟩
          have hlift := exists_periodic_ann_of_addSubgroup H h1 h2 h3 h4
          dsimp only at hlift
          rw [hemb] at hlift
          exact ⟨AddMonoidAlgebra.mapDomainRingHom K H.subtype (eqR q'), hlift⟩

end TwoGenPeriodicAnn

end Tricycle
