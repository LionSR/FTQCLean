/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Dual

/-!
# Generalized Hamming weights and Wei's duality theorem

For a linear code `C ⊆ K^n` of dimension `k` and `1 ≤ r ≤ k`, the `r`-th **generalized Hamming
weight** `d_r(C)` is the least number of coordinates that support an `r`-dimensional subcode
(Wei 1991). We use the equivalent description through shortened codes: with
`C(I) = {c ∈ C : supp c ⊆ I}` and
`F_C(t) = max_{|I| = t} dim C(I)`,
`d_r(C) = min {t : F_C(t) ≥ r}`. Here `d_1(C)` is the minimum distance.

`F_C` starts at `0`, ends at `k`, and grows by at most one at each step, so the `d_r(C)` are the
`k` places where it jumps. A dimension count gives the key identity
`dim C(I) + (n - k) = |I| + dim C^⊥(Iᶜ)`,
so `F_{C^⊥}(n - t) + t = F_C(t) + (n - k)`: `F_{C^⊥}` jumps at `n + 1 - t` exactly when `F_C`
does not jump at `t`. This is **Wei's duality theorem**:

`{d_r(C) : 1 ≤ r ≤ k}` and `{n + 1 - d_s(C^⊥) : 1 ≤ s ≤ n - k}` partition `{1, …, n}`.

## Main results

* `LinearCode.supported`, `LinearCode.finrank_supported`, `LinearCode.dual_sup_supported`.
* `LinearCode.finrank_inf_supported_dual`: `dim C^⊥(Iᶜ) + k + |I| = n + dim C(I)`.
* `LinearCode.F`: the profile `F_C`; `F_zero`, `F_card`, `F_le_succ`, `F_succ_le`, `F_mono`.
* `LinearCode.F_dual`: `F_{C^⊥}(n - t) + t = F_C(t) + (n - k)`.
* `LinearCode.ghw`: the generalized Hamming weights; `jump_iff`; `ghw_one_le` and
  `exists_hammingNorm_le_ghw_one` (`d_1` is the minimum distance).
* `LinearCode.ghw_lt_ghw`: **Wei's monotonicity**, `d_r < d_{r+1}`.
* `LinearCode.ghw_le`: the **generalized Singleton bound** `d_r ≤ n - k + r`.
* `LinearCode.wei_duality`: **Wei's duality theorem**.
-/

open Finset Module

namespace LinearCode

variable {K ι : Type*} [Field K]

/-- The words supported in the coordinate set `I`. -/
def supported (I : Finset ι) : Submodule K (ι → K) where
  carrier := {x | ∀ i, i ∉ I → x i = 0}
  add_mem' hx hy i hi := by simp [hx i hi, hy i hi]
  zero_mem' i _ := rfl
  smul_mem' c x hx i hi := by simp [hx i hi]

theorem mem_supported {I : Finset ι} {x : ι → K} :
    x ∈ supported I ↔ ∀ i, i ∉ I → x i = 0 := Iff.rfl

theorem supported_mono {I J : Finset ι} (h : I ⊆ J) :
    (supported I : Submodule K (ι → K)) ≤ supported J :=
  fun _ hx i hi => hx i fun hI => hi (h hI)

@[simp] theorem supported_empty : (supported ∅ : Submodule K (ι → K)) = ⊥ := by
  ext x
  simp only [mem_supported, notMem_empty, not_false_eq_true, forall_const, Submodule.mem_bot]
  exact ⟨fun h => funext h, fun h i => by rw [h]; rfl⟩

/-- The words supported in `I` form a space of dimension `|I|`. -/
theorem finrank_supported (I : Finset ι) :
    finrank K (supported I : Submodule K (ι → K)) = #I := by
  classical
  let e : (supported I : Submodule K (ι → K)) ≃ₗ[K] (I → K) :=
    { toFun := fun x i => x.val i
      invFun := fun y => ⟨fun i => if h : i ∈ I then y ⟨i, h⟩ else 0, fun i hi => by simp [hi]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun x => Subtype.ext (funext fun i => by
        by_cases hi : i ∈ I
        · simp [hi]
        · simp [hi, x.property i hi])
      right_inv := fun y => funext fun i => by simp [i.property] }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

variable [Fintype ι]

@[simp] theorem supported_univ : (supported univ : Submodule K (ι → K)) = ⊤ := by
  ext x
  simp [mem_supported]

/-- `(C + K^I)^⊥ = C^⊥ ∩ K^{Iᶜ}`. -/
theorem dual_sup_supported [DecidableEq ι] (C : LinearCode K ι) (I : Finset ι) :
    (C ⊔ supported I).dual = C.dual ⊓ supported Iᶜ := by
  ext y
  simp only [Submodule.mem_inf, mem_dual, mem_supported, mem_compl, not_not]
  constructor
  · intro h
    refine ⟨fun x hx => h x (Submodule.mem_sup_left hx), fun i hi => ?_⟩
    have := h (Pi.single i 1) (Submodule.mem_sup_right fun j hj => by
      simp [show j ≠ i from fun h => hj (by rw [h]; exact hi)])
    rwa [single_dotProduct, one_mul] at this
  · rintro ⟨h1, h2⟩ x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    rw [add_dotProduct, h1 a ha, zero_add]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i ∈ I
    · rw [h2 i hi, mul_zero]
    · rw [hb i hi, zero_mul]

/-- **Shortening versus puncturing.** `dim C^⊥(Iᶜ) + k + |I| = n + dim C(I)`. -/
theorem finrank_inf_supported_dual [DecidableEq ι] (C : LinearCode K ι) (I : Finset ι) :
    finrank K (C.dual ⊓ supported Iᶜ : Submodule K (ι → K)) + finrank K C + #I =
      Fintype.card ι + finrank K (C ⊓ supported I : Submodule K (ι → K)) := by
  have h1 := finrank_dual_add_finrank (C ⊔ supported I)
  rw [dual_sup_supported] at h1
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq C (supported I)
  rw [finrank_supported] at h2
  omega

/-- The profile `F_C(t) = max_{|I| = t} dim C(I)`. -/
noncomputable def F (C : LinearCode K ι) (t : ℕ) : ℕ :=
  (univ.powersetCard t).sup fun I => finrank K (C ⊓ supported I : Submodule K (ι → K))

theorem le_F (C : LinearCode K ι) {I : Finset ι} :
    finrank K (C ⊓ supported I : Submodule K (ι → K)) ≤ F C #I :=
  Finset.le_sup (f := fun I => finrank K (C ⊓ supported I : Submodule K (ι → K)))
    (mem_powersetCard.2 ⟨subset_univ _, rfl⟩)

theorem exists_F (C : LinearCode K ι) {t : ℕ} (ht : t ≤ Fintype.card ι) :
    ∃ I : Finset ι, #I = t ∧ finrank K (C ⊓ supported I : Submodule K (ι → K)) = F C t := by
  have hne : (univ.powersetCard t : Finset (Finset ι)).Nonempty :=
    powersetCard_nonempty.2 (by rwa [card_univ])
  obtain ⟨I, hI, h⟩ := Finset.exists_mem_eq_sup _ hne
    (fun I => finrank K (C ⊓ supported I : Submodule K (ι → K)))
  exact ⟨I, (mem_powersetCard.1 hI).2, h.symm⟩

theorem F_zero (C : LinearCode K ι) : F C 0 = 0 := by
  simp [F, powersetCard_zero]

theorem F_card (C : LinearCode K ι) : F C (Fintype.card ι) = finrank K C := by
  rw [F, ← card_univ, powersetCard_self, sup_singleton, supported_univ, inf_top_eq]

theorem F_le_succ (C : LinearCode K ι) {t : ℕ} (ht : t < Fintype.card ι) :
    F C t ≤ F C (t + 1) := by
  classical
  obtain ⟨I, hI, h⟩ := exists_F C ht.le
  obtain ⟨j, hj⟩ : ∃ j, j ∉ I := by
    by_contra h'
    push Not at h'
    have : I = univ := eq_univ_of_forall h'
    rw [this, card_univ] at hI
    omega
  have := le_F C (I := insert j I)
  rw [card_insert_of_notMem hj, hI] at this
  rw [← h]
  exact (Submodule.finrank_mono (inf_le_inf_left _ (supported_mono (subset_insert j I)))).trans
    this

theorem F_le_card (C : LinearCode K ι) (t : ℕ) : F C t ≤ t := by
  refine Finset.sup_le fun I hI => ?_
  rw [← (mem_powersetCard.1 hI).2, ← finrank_supported (K := K)]
  exact Submodule.finrank_mono inf_le_right

omit [Fintype ι] in
/-- Removing one coordinate lowers the dimension of a shortened code by at most one. -/
theorem finrank_inf_supported_le [Finite ι] [DecidableEq ι] (C : LinearCode K ι) {I : Finset ι}
    {i : ι} :
    finrank K (C ⊓ supported I : Submodule K (ι → K)) ≤
      finrank K (C ⊓ supported (I.erase i) : Submodule K (ι → K)) + 1 := by
  cases nonempty_fintype ι
  set H := LinearMap.ker (LinearMap.proj i : (ι → K) →ₗ[K] K)
  have hH : Fintype.card ι ≤ finrank K H + 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker (LinearMap.proj i : (ι → K) →ₗ[K] K)
    have hHk : finrank K H =
        finrank K (LinearMap.ker (LinearMap.proj i : (ι → K) →ₗ[K] K)) := rfl
    have h' := Submodule.finrank_le (LinearMap.range (LinearMap.proj i : (ι → K) →ₗ[K] K))
    rw [Module.finrank_fintype_fun_eq_card] at h
    rw [Module.finrank_self] at h'
    omega
  have heq : (C ⊓ supported I : Submodule K (ι → K)) ⊓ H = C ⊓ supported (I.erase i) := by
    ext x
    simp only [Submodule.mem_inf, mem_supported, H, LinearMap.mem_ker, LinearMap.proj_apply]
    constructor
    · rintro ⟨⟨hC, hI⟩, hi⟩
      refine ⟨hC, fun j hj => ?_⟩
      by_cases hji : j = i
      · rw [hji, hi]
      · exact hI j fun h => hj (mem_erase.2 ⟨hji, h⟩)
    · rintro ⟨hC, hI⟩
      exact ⟨⟨hC, fun j hj => hI j fun h => hj (mem_of_mem_erase h)⟩,
        hI i fun h => (ne_of_mem_erase h) rfl⟩
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (C ⊓ supported I) H
  have h3 := Submodule.finrank_le ((C ⊓ supported I : Submodule K (ι → K)) ⊔ H)
  rw [heq] at h2
  rw [Module.finrank_fintype_fun_eq_card] at h3
  omega

theorem F_succ_le (C : LinearCode K ι) (t : ℕ) : F C (t + 1) ≤ F C t + 1 := by
  classical
  refine Finset.sup_le fun I hI => ?_
  have hI' := (mem_powersetCard.1 hI).2
  obtain ⟨i, hi⟩ : I.Nonempty := by
    rw [← card_pos, hI']
    omega
  refine (finrank_inf_supported_le C (i := i)).trans ?_
  have := le_F C (I := I.erase i)
  rw [card_erase_of_mem hi, hI', Nat.add_sub_cancel] at this
  omega

theorem F_mono (C : LinearCode K ι) {t t' : ℕ} (h : t ≤ t') (ht' : t' ≤ Fintype.card ι) :
    F C t ≤ F C t' := by
  induction t', h using Nat.le_induction with
  | base => exact le_rfl
  | succ t' h ih => exact (ih (by omega)).trans (F_le_succ C (by omega))

/-- **The duality of profiles.** `F_{C^⊥}(n - t) + t = F_C(t) + (n - k)`. -/
theorem F_dual (C : LinearCode K ι) {t : ℕ} (ht : t ≤ Fintype.card ι) :
    F C.dual (Fintype.card ι - t) + t + finrank K C = F C t + Fintype.card ι := by
  classical
  apply le_antisymm
  · obtain ⟨J, hJ, h⟩ := exists_F C.dual (t := Fintype.card ι - t) (by omega)
    have hk := finrank_inf_supported_dual C Jᶜ
    rw [compl_compl, h, card_compl] at hk
    have := le_F C (I := Jᶜ)
    rw [card_compl, hJ] at this
    have e : Fintype.card ι - (Fintype.card ι - t) = t := by omega
    rw [e] at this
    omega
  · obtain ⟨I, hI, h⟩ := exists_F C ht
    have hk := finrank_inf_supported_dual C I
    rw [h, hI] at hk
    have := le_F C.dual (I := Iᶜ)
    rw [card_compl, hI] at this
    omega

/-- The `r`-th generalized Hamming weight `d_r(C) = min {t : F_C(t) ≥ r}`. -/
noncomputable def ghw (C : LinearCode K ι) (r : ℕ) : ℕ := sInf {t | r ≤ F C t}

theorem le_F_ghw (C : LinearCode K ι) {r : ℕ} (hr : r ≤ finrank K C) : r ≤ F C (ghw C r) :=
  Nat.sInf_mem (s := {t | r ≤ F C t}) ⟨Fintype.card ι, by rwa [Set.mem_ofPred_eq, F_card]⟩

theorem ghw_le_of (C : LinearCode K ι) {r t : ℕ} (h : r ≤ F C t) : ghw C r ≤ t :=
  Nat.sInf_le h

theorem F_lt_of_lt_ghw (C : LinearCode K ι) {r t : ℕ} (h : t < ghw C r) : F C t < r := by
  by_contra h'
  push Not at h'
  have := ghw_le_of C h'
  omega

theorem ghw_le_card (C : LinearCode K ι) {r : ℕ} (hr : r ≤ finrank K C) :
    ghw C r ≤ Fintype.card ι :=
  ghw_le_of C (by rwa [F_card])

theorem one_le_ghw (C : LinearCode K ι) {r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ finrank K C) :
    1 ≤ ghw C r := by
  by_contra h
  have h0 : ghw C r = 0 := by omega
  have := le_F_ghw C hr
  rw [h0, F_zero] at this
  omega

/-- `d_1(C)` is at most the weight of every nonzero codeword. -/
theorem ghw_one_le [DecidableEq K] (C : LinearCode K ι) {c : ι → K} (hc : c ∈ C) (hc0 : c ≠ 0) :
    ghw C 1 ≤ hammingNorm c := by
  classical
  refine ghw_le_of C ?_
  have hI : (univ.filter fun i => c i ≠ 0).card = hammingNorm c := rfl
  rw [← hI]
  refine le_trans ?_ (le_F C)
  rw [Nat.one_le_iff_ne_zero]
  intro h0
  rw [Submodule.finrank_eq_zero] at h0
  have hmem : c ∈ (C ⊓ supported (univ.filter fun i => c i ≠ 0) : Submodule K (ι → K)) :=
    ⟨hc, fun i hi => by simpa using hi⟩
  rw [h0] at hmem
  exact hc0 ((Submodule.mem_bot K).1 hmem)

/-- `d_1(C)` is attained: some nonzero codeword has weight at most `d_1(C)`. So `d_1(C)` is the
minimum distance of `C`. -/
theorem exists_hammingNorm_le_ghw_one [DecidableEq K] (C : LinearCode K ι)
    (hk : 1 ≤ finrank K C) : ∃ c ∈ C, c ≠ 0 ∧ hammingNorm c ≤ ghw C 1 := by
  obtain ⟨I, hI, h⟩ := exists_F C (ghw_le_card C hk)
  have h1 := le_F_ghw C hk
  have hne : (C ⊓ supported I : Submodule K (ι → K)) ≠ ⊥ := fun hb => by
    rw [hb, finrank_bot] at h
    omega
  obtain ⟨c, ⟨hcC, hcI⟩, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨c, hcC, hc0, ?_⟩
  rw [← hI]
  refine Finset.card_le_card fun i hi => ?_
  by_contra hiI
  exact (Finset.mem_filter.1 hi).2 (hcI i hiI)

/-- **The jumps of the profile are the generalized Hamming weights.** -/
theorem jump_iff (C : LinearCode K ι) {t : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ Fintype.card ι) :
    F C (t - 1) < F C t ↔ ∃ r, 1 ≤ r ∧ r ≤ finrank K C ∧ ghw C r = t := by
  constructor
  · intro h
    refine ⟨F C t, by omega, ?_, ?_⟩
    · rw [← F_card]
      exact F_mono C htn le_rfl
    · apply le_antisymm (ghw_le_of C le_rfl)
      by_contra hlt
      push Not at hlt
      have := le_F_ghw C (r := F C t) (by rw [← F_card]; exact F_mono C htn le_rfl)
      have := F_mono C (t := ghw C (F C t)) (t' := t - 1) (by omega) (by omega)
      omega
  · rintro ⟨r, hr1, hr, rfl⟩
    have h1 := le_F_ghw C hr
    have h2 := F_lt_of_lt_ghw C (r := r) (t := ghw C r - 1) (by omega)
    omega

/-- **Wei's monotonicity.** `d_r(C) < d_{r+1}(C)` for `1 ≤ r < k`. -/
theorem ghw_lt_ghw (C : LinearCode K ι) {r : ℕ} (hr : r + 1 ≤ finrank K C) :
    ghw C r < ghw C (r + 1) := by
  by_contra h
  push Not at h
  have h1 := le_F_ghw C hr
  have h2 := F_mono C h (ghw_le_card C (by omega))
  have h0 : 1 ≤ ghw C r := by
    have := one_le_ghw C (r := r + 1) (by omega) hr
    omega
  have h3 := F_succ_le C (ghw C r - 1)
  rw [Nat.sub_add_cancel h0] at h3
  have h4 := F_lt_of_lt_ghw C (r := r) (t := ghw C r - 1) (by omega)
  omega

/-- **The generalized Singleton bound.** `d_r(C) ≤ n - k + r` for `r ≤ k`. -/
theorem ghw_le (C : LinearCode K ι) {r : ℕ} (hr : r ≤ finrank K C) :
    ghw C r ≤ Fintype.card ι - finrank K C + r := by
  have hk := Submodule.finrank_le C
  rw [Module.finrank_fintype_fun_eq_card] at hk
  refine ghw_le_of C ?_
  have key : ∀ j, j ≤ finrank K C → finrank K C - j ≤ F C (Fintype.card ι - j) := by
    intro j
    induction j with
    | zero => intro _; rw [Nat.sub_zero, Nat.sub_zero, F_card]
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := F_succ_le C (Fintype.card ι - (j + 1))
      rw [show Fintype.card ι - (j + 1) + 1 = Fintype.card ι - j by omega] at h2
      omega
  have := key (finrank K C - r) (by omega)
  rwa [show Fintype.card ι - (finrank K C - r) = Fintype.card ι - finrank K C + r by omega,
    show finrank K C - (finrank K C - r) = r by omega] at this

/-- **Wei's duality theorem.** For `1 ≤ t ≤ n`, `t` is a generalized Hamming weight of `C` if
and only if `n + 1 - t` is not a generalized Hamming weight of `C^⊥`. -/
theorem wei_duality (C : LinearCode K ι) {t : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ Fintype.card ι) :
    (∃ r, 1 ≤ r ∧ r ≤ finrank K C ∧ ghw C r = t) ↔
      ¬ ∃ s, 1 ≤ s ∧ s ≤ finrank K C.dual ∧ ghw C.dual s = Fintype.card ι + 1 - t := by
  rw [← jump_iff C ht1 htn, ← jump_iff C.dual (by omega) (by omega)]
  have h1 := F_dual C htn
  have h2 := F_dual C (t := t - 1) (by omega)
  rw [show Fintype.card ι - (t - 1) = Fintype.card ι + 1 - t by omega] at h2
  rw [show Fintype.card ι + 1 - t - 1 = Fintype.card ι - t by omega]
  have hmono := F_mono C (t := t - 1) (t' := t) (by omega) htn
  omega

end LinearCode
