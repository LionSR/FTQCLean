/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.QuditAMEPairing

/-!
# Stabilizer `AME(14, q)` / `AME(13, q)` for `q ≥ 5` and higher-length `Sh₀` bounds

This file introduces a unitary complementary-minor criterion for `7 × 7` Hermitian-unitary
circulant MDS matrices over finite fields `𝔽_{q²}` (requiring only the `≤ 3 × 3` minors with row
`0` fixed, `7 + 126 + 525 = 658` determinant checks instead of all `3,431` submatrices), and
applies it together with `QuditAMEPairing.lean` and `QuditMDSAME.lean` to prove:

* **Explicit kernel-verified `AME(14, q)`, pure `((13, q, 7))_q` quantum MDS codes, and
  `AME(13, q)`** for every missing prime power `5 ≤ q < 13`:
  * `QCode.exists_ame_fourteen_ququint`, `QCode.exists_ame_thirteen_ququint` (`GF(25)`)
  * `QCode.exists_ame_fourteen_qusept`, `QCode.exists_ame_thirteen_qusept` (`GF(49)`)
  * `QCode.exists_ame_fourteen_quooct`, `QCode.exists_ame_thirteen_quooct` (`GF(64)`)
  * `QCode.exists_ame_fourteen_qunine`, `QCode.exists_ame_thirteen_qunine` (`GF(81)`)
  * `QCode.exists_ame_fourteen_queleven`, `QCode.exists_ame_thirteen_queleven` (`GF(121)`)
* **Composite and prime-power families for `n = 13` and `n = 14`**:
  * `QCode.exists_ame_fourteen_of_primePow_factors_ge_five`,
    `QCode.exists_ame_fourteen_of_primePow_ge_five`: `AME(14, d)` for every `d ≥ 1` whose
    prime-power factors are all `≥ 5` (every prime power `q ≥ 5`).
  * `QCode.exists_pure_quantumMDS_thirteen_of_primePow_factors_ge_five`,
    `QCode.exists_ame_thirteen_of_primePow_factors_ge_five`,
    `QCode.exists_ame_thirteen_of_primePow_ge_five`: pure `((13, d, 7))_d` quantum MDS codes and
    `AME(13, d)` for every `d ≥ 1` whose prime-power factors are all `≥ 5` (every prime power
    `q ≥ 5`).
* **Higher-length even `Sh₀` dimension lower bounds** (Huber–Eltschka–Siewert–Gühne,
  arXiv:1708.06298, Theorem 10):
  * `QCode.five_le_dim_of_ame_sixteen`: `AME(16, d) ⇒ 5 ≤ d` (ruling out `d = 2, 3, 4` for all
    stabilizer and nonadditive codes).
  * `QCode.five_le_dim_of_ame_twenty`: `AME(20, d) ⇒ 5 ≤ d`.
-/

open Finset Matrix Module

namespace QuditStabAME

/-! ### Unitary complementary-minor `7 × 7` circulant MDS criterion -/

section Circ7UnitaryMDS

/-- Explicit `2 × 2` determinant over any commutative ring. -/
def det2L {R : Type*} [CommRing R] (a b c d : R) : R :=
  a * d - b * c

/-- Explicit `3 × 3` determinant over any commutative ring. -/
def det3L {R : Type*} [CommRing R] (a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ : R) : R :=
  a₀₀ * (a₁₁ * a₂₂ - a₁₂ * a₂₁) -
  a₀₁ * (a₁₀ * a₂₂ - a₁₂ * a₂₀) +
  a₀₂ * (a₁₀ * a₂₁ - a₁₁ * a₂₀)

/-- If a `7 × 7` circulant matrix `M i j = row (j - i)` over an integral domain `L` has all
`1 × 1`, `2 × 2`, and `3 × 3` submatrices containing row `0` invertible, then no nonzero vector
`v : Fin 7 → L` of weight `≤ 3` satisfies `(Mᵀ *ᵥ v) c = 0` on `≥ |supp v|` coordinates `c`. -/
private theorem orderEmbOfFin_zero_eq_zero {S : Finset (Fin 7)} {k : ℕ} (hk : S.card = k)
    (hk0 : 0 < k) (h0S : (0 : Fin 7) ∈ S) : (S.orderEmbOfFin hk) ⟨0, hk0⟩ = 0 := by
  have hle : (S.orderEmbOfFin hk) ⟨0, hk0⟩ ≤ 0 := by
    obtain ⟨j, hj⟩ := (S.orderIsoOfFin hk).surjective ⟨0, h0S⟩
    have hjle : (⟨0, hk0⟩ : Fin k) ≤ j := Nat.zero_le j.val
    have hmono : (S.orderEmbOfFin hk) ⟨0, hk0⟩ ≤ (S.orderEmbOfFin hk) j :=
      (S.orderEmbOfFin hk).monotone hjle
    have hjval : (S.orderEmbOfFin hk) j = 0 := congrArg Subtype.val hj
    exact hjval ▸ hmono
  exact le_antisymm hle (Fin.zero_le _)

private theorem circ7_no_small_transpose_kernel {L : Type*} [CommRing L] [IsDomain L]
    [DecidableEq L]
    (row : Fin 7 → L)
    (h1 : ∀ c₀ : Fin 7, row c₀ ≠ 0)
    (h2 : ∀ i₁ : Fin 7, 0 < i₁ → ∀ c₀ : Fin 7, ∀ c₁ : Fin 7, c₀ < c₁ →
      det2L (row c₀) (row c₁) (row (c₀ - i₁)) (row (c₁ - i₁)) ≠ 0)
    (h3 : ∀ i₁ : Fin 7, 0 < i₁ → ∀ i₂ : Fin 7, i₁ < i₂ →
      ∀ c₀ : Fin 7, ∀ c₁ : Fin 7, c₀ < c₁ → ∀ c₂ : Fin 7, c₁ < c₂ →
        det3L (row c₀) (row c₁) (row c₂)
          (row (c₀ - i₁)) (row (c₁ - i₁)) (row (c₂ - i₁))
          (row (c₀ - i₂)) (row (c₁ - i₂)) (row (c₂ - i₂)) ≠ 0)
    (u : Fin 7 → L) (hu0 : u ≠ 0)
    (hsupp : (univ.filter (fun i : Fin 7 => u i ≠ 0)).card ≤ 3)
    (hzeros : (univ.filter (fun i : Fin 7 => u i ≠ 0)).card ≤
      (univ.filter (fun c : Fin 7 => ∑ i : Fin 7, row (c - i) * u i = 0)).card) :
    False := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 7, u i₀ ≠ 0 := Function.ne_iff.1 hu0
  -- Shift `u` by `i₀` so `0` lies in the support of `u'`.
  let u' : Fin 7 → L := fun i => u (i + i₀)
  have hu'0 : u' 0 ≠ 0 := by simpa [u'] using hi₀
  let S : Finset (Fin 7) := univ.filter (fun i : Fin 7 => u' i ≠ 0)
  let Z : Finset (Fin 7) := univ.filter (fun c : Fin 7 => ∑ i : Fin 7, row (c - i) * u' i = 0)
  have hS_card : S.card = (univ.filter (fun i : Fin 7 => u i ≠ 0)).card := by
    let e : Fin 7 ≃ Fin 7 := Equiv.addRight i₀
    refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
    · intro i hi; exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hi).2⟩
    · intro _ _ _ _ h; exact e.injective h
    · intro j hj
      refine ⟨e.symm j, mem_filter.2 ⟨mem_univ _, ?_⟩, e.apply_symm_apply j⟩
      have hj' := (mem_filter.1 hj).2
      have hadd : e.symm j + i₀ = j := e.apply_symm_apply j
      simpa [u', hadd] using hj'
  have hsum_shift : ∀ c : Fin 7,
      (∑ i : Fin 7, row (c - i) * u' i) = ∑ i : Fin 7, row ((c + i₀) - i) * u i := fun c => by
    let e : Fin 7 ≃ Fin 7 := Equiv.addRight i₀
    refine Fintype.sum_equiv e _ _ fun i => ?_
    have hsub : (c + i₀) - e i = c - i := add_sub_add_right_eq_sub c i i₀
    rw [hsub]; rfl
  have hZ_card : Z.card =
      (univ.filter (fun c : Fin 7 => ∑ i : Fin 7, row (c - i) * u i = 0)).card := by
    let e : Fin 7 ≃ Fin 7 := Equiv.addRight i₀
    refine Finset.card_bij (fun c _ => e c) ?_ ?_ ?_
    · intro c hc
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      have hc' := (mem_filter.1 hc).2
      simpa [hsum_shift c, e] using hc'
    · intro _ _ _ _ h; exact e.injective h
    · intro c hc
      refine ⟨e.symm c, mem_filter.2 ⟨mem_univ _, ?_⟩, e.apply_symm_apply c⟩
      have hc' := (mem_filter.1 hc).2
      have hadd : e.symm c + i₀ = c := e.apply_symm_apply c
      simpa [hsum_shift, hadd] using hc'
  have h0S : (0 : Fin 7) ∈ S := mem_filter.2 ⟨mem_univ _, hu'0⟩
  have hSle3 : S.card ≤ 3 := hS_card ▸ hsupp
  have hSleZ : S.card ≤ Z.card := by omega
  have hSpos : 1 ≤ S.card := card_pos.2 ⟨0, h0S⟩
  obtain ⟨C, hCZ, hCcard⟩ := exists_subset_card_eq hSleZ
  have hsum_S : ∀ c ∈ C, ∑ i ∈ S, row (c - i) * u' i = 0 := fun c hc => by
    have h0 := (mem_filter.1 (hCZ hc)).2
    rw [← h0]
    exact Finset.sum_subset (subset_univ S) fun i _ hi => by
      have hui : u' i = 0 := by
        by_contra hne; exact hi (mem_filter.2 ⟨mem_univ _, hne⟩)
      rw [hui, mul_zero]
  interval_cases hr : S.card
  · -- `r = 1`
    have hS1 : S = {0} := by
      apply eq_singleton_iff_unique_mem.2 ⟨h0S, fun i hi => ?_⟩
      have hcard1 := card_le_one.1 (by omega : S.card ≤ 1)
      exact hcard1 i hi 0 h0S
    obtain ⟨c₀, rfl⟩ := card_eq_one.1 (by omega : C.card = 1)
    have eq0 := hsum_S c₀ (mem_singleton_self c₀)
    rw [hS1, sum_singleton, sub_zero] at eq0
    exact (mul_eq_zero.1 eq0).elim (h1 c₀) hu'0
  · -- `r = 2`
    let eS := S.orderEmbOfFin hr
    let i₁ := eS ⟨1, by omega⟩
    have hi0_eq : eS ⟨0, by omega⟩ = 0 := orderEmbOfFin_zero_eq_zero hr (by omega) h0S
    have hi1_pos : (0 : Fin 7) < i₁ :=
      hi0_eq ▸ eS.strictMono (by decide : (0 : Fin 2) < 1)
    have hS2 : S = {0, i₁} := by
      ext x
      simp only [mem_insert, mem_singleton]
      constructor
      · intro hx
        obtain ⟨j, hj⟩ := (S.orderIsoOfFin hr).surjective ⟨x, hx⟩
        fin_cases j
        · left; exact (congrArg Subtype.val hj).symm.trans hi0_eq
        · right; exact (congrArg Subtype.val hj).symm
      · rintro (rfl | rfl)
        · exact h0S
        · exact orderEmbOfFin_mem S hr ⟨1, by omega⟩
    let eC := C.orderEmbOfFin (by omega : C.card = 2)
    let c₀ := eC ⟨0, by omega⟩
    let c₁ := eC ⟨1, by omega⟩
    have hc01 : c₀ < c₁ := eC.strictMono (by decide : (0 : Fin 2) < 1)
    have eq0 := hsum_S c₀ (orderEmbOfFin_mem C _ ⟨0, by omega⟩)
    have eq1 := hsum_S c₁ (orderEmbOfFin_mem C _ ⟨1, by omega⟩)
    rw [hS2, sum_pair hi1_pos.ne, sub_zero] at eq0 eq1
    have hD : det2L (row c₀) (row c₁) (row (c₀ - i₁)) (row (c₁ - i₁)) * u' 0 = 0 := by
      dsimp only [det2L]; linear_combination row (c₁ - i₁) * eq0 - row (c₀ - i₁) * eq1
    exact (mul_eq_zero.1 hD).elim (h2 i₁ hi1_pos c₀ c₁ hc01) hu'0
  · -- `r = 3`
    let eS := S.orderEmbOfFin hr
    let i₁ := eS ⟨1, by omega⟩
    let i₂ := eS ⟨2, by omega⟩
    have hi0_eq : eS ⟨0, by omega⟩ = 0 := orderEmbOfFin_zero_eq_zero hr (by omega) h0S
    have hi1_pos : (0 : Fin 7) < i₁ :=
      hi0_eq ▸ eS.strictMono (by decide : (0 : Fin 3) < 1)
    have hi12 : i₁ < i₂ := eS.strictMono (by decide : (1 : Fin 3) < 2)
    have hS3 : S = {0, i₁, i₂} := by
      ext x
      simp only [mem_insert, mem_singleton]
      constructor
      · intro hx
        obtain ⟨j, hj⟩ := (S.orderIsoOfFin hr).surjective ⟨x, hx⟩
        fin_cases j
        · left; exact (congrArg Subtype.val hj).symm.trans hi0_eq
        · right; left; exact (congrArg Subtype.val hj).symm
        · right; right; exact (congrArg Subtype.val hj).symm
      · rintro (rfl | rfl | rfl)
        · exact h0S
        · exact orderEmbOfFin_mem S hr ⟨1, by omega⟩
        · exact orderEmbOfFin_mem S hr ⟨2, by omega⟩
    let eC := C.orderEmbOfFin (by omega : C.card = 3)
    let c₀ := eC ⟨0, by omega⟩
    let c₁ := eC ⟨1, by omega⟩
    let c₂ := eC ⟨2, by omega⟩
    have hc01 : c₀ < c₁ := eC.strictMono (by decide : (0 : Fin 3) < 1)
    have hc12 : c₁ < c₂ := eC.strictMono (by decide : (1 : Fin 3) < 2)
    have eq0 := hsum_S c₀ (orderEmbOfFin_mem C _ ⟨0, by omega⟩)
    have eq1 := hsum_S c₁ (orderEmbOfFin_mem C _ ⟨1, by omega⟩)
    have eq2 := hsum_S c₂ (orderEmbOfFin_mem C _ ⟨2, by omega⟩)
    have hnot0 : (0 : Fin 7) ∉ ({i₁, i₂} : Finset (Fin 7)) := by
      simp [hi1_pos.ne, (hi1_pos.trans hi12).ne]
    rw [hS3, sum_insert hnot0, sum_pair hi12.ne, sub_zero] at eq0 eq1 eq2
    have hD : det3L (row c₀) (row c₁) (row c₂)
        (row (c₀ - i₁)) (row (c₁ - i₁)) (row (c₂ - i₁))
        (row (c₀ - i₂)) (row (c₁ - i₂)) (row (c₂ - i₂)) * u' 0 = 0 := by
      dsimp only [det3L]
      linear_combination
        (row (c₁ - i₁) * row (c₂ - i₂) - row (c₂ - i₁) * row (c₁ - i₂)) * eq0 -
        (row (c₀ - i₁) * row (c₂ - i₂) - row (c₂ - i₁) * row (c₀ - i₂)) * eq1 +
        (row (c₀ - i₁) * row (c₁ - i₂) - row (c₁ - i₁) * row (c₀ - i₂)) * eq2
    exact (mul_eq_zero.1 hD).elim (h3 i₁ hi1_pos i₂ hi12 c₀ c₁ hc01 c₂ hc12) hu'0

/-- Companion half-size kernel lemma for `M *ᵥ z = 0` (used in Case 2 after Hermitian inversion):
if a `7 × 7` circulant matrix `M i j = row (j - i)` has all `1 × 1`, `2 × 2`, and `3 × 3`
submatrices containing row `0` invertible, then no nonzero `z : Fin 7 → L` of weight `≤ 3`
satisfies `(M *ᵥ z) i = 0` on `≥ |supp z|` coordinates `i`. -/
private theorem circ7_no_small_mulVec_kernel {L : Type*} [CommRing L] [IsDomain L]
    [DecidableEq L]
    (row : Fin 7 → L)
    (h1 : ∀ c₀ : Fin 7, row c₀ ≠ 0)
    (h2 : ∀ i₁ : Fin 7, 0 < i₁ → ∀ c₀ : Fin 7, ∀ c₁ : Fin 7, c₀ < c₁ →
      det2L (row c₀) (row c₁) (row (c₀ - i₁)) (row (c₁ - i₁)) ≠ 0)
    (h3 : ∀ i₁ : Fin 7, 0 < i₁ → ∀ i₂ : Fin 7, i₁ < i₂ →
      ∀ c₀ : Fin 7, ∀ c₁ : Fin 7, c₀ < c₁ → ∀ c₂ : Fin 7, c₁ < c₂ →
        det3L (row c₀) (row c₁) (row c₂)
          (row (c₀ - i₁)) (row (c₁ - i₁)) (row (c₂ - i₁))
          (row (c₀ - i₂)) (row (c₁ - i₂)) (row (c₂ - i₂)) ≠ 0)
    (z : Fin 7 → L) (hz0 : z ≠ 0)
    (hsupp : (univ.filter (fun j : Fin 7 => z j ≠ 0)).card ≤ 3)
    (hzeros : (univ.filter (fun j : Fin 7 => z j ≠ 0)).card ≤
      (univ.filter (fun i : Fin 7 => ∑ j : Fin 7, row (j - i) * z j = 0)).card) :
    False := by
  have hSpos : 1 ≤ (univ.filter (fun j : Fin 7 => z j ≠ 0)).card := by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.1 hz0
    exact card_pos.2 ⟨j₀, mem_filter.2 ⟨mem_univ _, hj₀⟩⟩
  have hZpos : 1 ≤ (univ.filter (fun i : Fin 7 => ∑ j : Fin 7, row (j - i) * z j = 0)).card :=
    le_trans hSpos hzeros
  obtain ⟨i₀, hi₀⟩ := card_pos.1 hZpos
  -- Shift by `i₀` so `0` lies in the zero-row set `R`.
  let z' : Fin 7 → L := fun j => z (j + i₀)
  let C : Finset (Fin 7) := univ.filter (fun j : Fin 7 => z' j ≠ 0)
  let Z : Finset (Fin 7) := univ.filter (fun i : Fin 7 => ∑ j : Fin 7, row (j - i) * z' j = 0)
  have hsum_shift : ∀ i : Fin 7,
      (∑ j : Fin 7, row (j - i) * z' j) = ∑ j : Fin 7, row (j - (i + i₀)) * z j := fun i => by
    let e : Fin 7 ≃ Fin 7 := Equiv.addRight i₀
    refine Fintype.sum_equiv e _ _ fun j => ?_
    have hsub : e j - (i + i₀) = j - i := add_sub_add_right_eq_sub j i i₀
    rw [hsub]; rfl
  have hC_card : C.card = (univ.filter (fun j : Fin 7 => z j ≠ 0)).card := by
    let e : Fin 7 ≃ Fin 7 := Equiv.addRight i₀
    refine Finset.card_bij (fun j _ => e j) ?_ ?_ ?_
    · intro j hj; exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hj).2⟩
    · intro _ _ _ _ h; exact e.injective h
    · intro j hj
      refine ⟨e.symm j, mem_filter.2 ⟨mem_univ _, ?_⟩, e.apply_symm_apply j⟩
      have hadd : e.symm j + i₀ = j := e.apply_symm_apply j
      simpa [z', hadd] using (mem_filter.1 hj).2
  have hZ_card : Z.card =
      (univ.filter (fun i : Fin 7 => ∑ j : Fin 7, row (j - i) * z j = 0)).card := by
    let e : Fin 7 ≃ Fin 7 := Equiv.addRight i₀
    refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
    · intro i hi
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      simpa [hsum_shift i, e] using (mem_filter.1 hi).2
    · intro _ _ _ _ h; exact e.injective h
    · intro i hi
      refine ⟨e.symm i, mem_filter.2 ⟨mem_univ _, ?_⟩, e.apply_symm_apply i⟩
      have hadd : e.symm i + i₀ = i := e.apply_symm_apply i
      simpa [hsum_shift, hadd] using (mem_filter.1 hi).2
  have h0Z : (0 : Fin 7) ∈ Z := by
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rw [hsum_shift 0, zero_add]
    exact (mem_filter.1 hi₀).2
  have hCle3 : C.card ≤ 3 := hC_card ▸ hsupp
  have hCleZ : C.card ≤ Z.card := by omega
  have hCpos : 1 ≤ C.card := hC_card ▸ hSpos
  -- Pick `R ⊆ Z` of size `C.card` containing `0`.
  have hZ_erase : C.card - 1 ≤ (Z.erase 0).card := by
    rw [card_erase_of_mem h0Z]; omega
  obtain ⟨R₀, hR₀sub, hR₀card⟩ := exists_subset_card_eq hZ_erase
  let R : Finset (Fin 7) := insert 0 R₀
  have h0notR₀ : (0 : Fin 7) ∉ R₀ := fun h => (mem_erase.1 (hR₀sub h)).1 rfl
  have hRsubZ : R ⊆ Z := insert_subset h0Z (hR₀sub.trans (erase_subset 0 Z))
  have hRcard : R.card = C.card := by rw [card_insert_of_notMem h0notR₀, hR₀card]; omega
  have h0R : (0 : Fin 7) ∈ R := mem_insert_self 0 R₀
  have hsum_C : ∀ i ∈ R, ∑ j ∈ C, row (j - i) * z' j = 0 := fun i hi => by
    have h0 := (mem_filter.1 (hRsubZ hi)).2
    rw [← h0]
    exact Finset.sum_subset (subset_univ C) fun j _ hj => by
      have hzj : z' j = 0 := by
        by_contra hne; exact hj (mem_filter.2 ⟨mem_univ _, hne⟩)
      rw [hzj, mul_zero]
  interval_cases hr : C.card
  · -- `r = 1`
    obtain ⟨c₀, hC1⟩ := card_eq_one.1 hr
    have hc₀_mem : c₀ ∈ C := hC1 ▸ mem_singleton_self c₀
    have hc₀_ne : z' c₀ ≠ 0 := (mem_filter.1 hc₀_mem).2
    have eq0 := hsum_C 0 h0R
    rw [hC1, sum_singleton, sub_zero] at eq0
    exact (mul_eq_zero.1 eq0).elim (h1 c₀) hc₀_ne
  · -- `r = 2`
    let eR := R.orderEmbOfFin (by omega : R.card = 2)
    let i₁ := eR ⟨1, by omega⟩
    have hi0_eq : eR ⟨0, by omega⟩ = 0 := orderEmbOfFin_zero_eq_zero (by omega) (by omega) h0R
    have hi1_pos : (0 : Fin 7) < i₁ :=
      hi0_eq ▸ eR.strictMono (by decide : (0 : Fin 2) < 1)
    let eC := C.orderEmbOfFin hr
    let c₀ := eC ⟨0, by omega⟩
    let c₁ := eC ⟨1, by omega⟩
    have hc01 : c₀ < c₁ := eC.strictMono (by decide : (0 : Fin 2) < 1)
    have hC2 : C = {c₀, c₁} := by
      ext x
      simp only [mem_insert, mem_singleton]
      constructor
      · intro hx
        obtain ⟨j, hj⟩ := (C.orderIsoOfFin hr).surjective ⟨x, hx⟩
        fin_cases j
        · left; exact (congrArg Subtype.val hj).symm
        · right; exact (congrArg Subtype.val hj).symm
      · rintro (rfl | rfl)
        · exact orderEmbOfFin_mem C hr ⟨0, by omega⟩
        · exact orderEmbOfFin_mem C hr ⟨1, by omega⟩
    have hc₀_ne : z' c₀ ≠ 0 := (mem_filter.1 (orderEmbOfFin_mem C hr ⟨0, by omega⟩)).2
    have eq0 := hsum_C 0 h0R
    have eq1 := hsum_C i₁ (orderEmbOfFin_mem R _ ⟨1, by omega⟩)
    rw [hC2, sum_pair hc01.ne, sub_zero, sub_zero] at eq0
    rw [hC2, sum_pair hc01.ne] at eq1
    have hD : det2L (row c₀) (row c₁) (row (c₀ - i₁)) (row (c₁ - i₁)) * z' c₀ = 0 := by
      dsimp only [det2L]; linear_combination row (c₁ - i₁) * eq0 - row c₁ * eq1
    exact (mul_eq_zero.1 hD).elim (h2 i₁ hi1_pos c₀ c₁ hc01) hc₀_ne
  · -- `r = 3`
    let eR := R.orderEmbOfFin (by omega : R.card = 3)
    let i₁ := eR ⟨1, by omega⟩
    let i₂ := eR ⟨2, by omega⟩
    have hi0_eq : eR ⟨0, by omega⟩ = 0 := orderEmbOfFin_zero_eq_zero (by omega) (by omega) h0R
    have hi1_pos : (0 : Fin 7) < i₁ :=
      hi0_eq ▸ eR.strictMono (by decide : (0 : Fin 3) < 1)
    have hi12 : i₁ < i₂ := eR.strictMono (by decide : (1 : Fin 3) < 2)
    let eC := C.orderEmbOfFin hr
    let c₀ := eC ⟨0, by omega⟩
    let c₁ := eC ⟨1, by omega⟩
    let c₂ := eC ⟨2, by omega⟩
    have hc01 : c₀ < c₁ := eC.strictMono (by decide : (0 : Fin 3) < 1)
    have hc12 : c₁ < c₂ := eC.strictMono (by decide : (1 : Fin 3) < 2)
    have hC3 : C = {c₀, c₁, c₂} := by
      ext x
      simp only [mem_insert, mem_singleton]
      constructor
      · intro hx
        obtain ⟨j, hj⟩ := (C.orderIsoOfFin hr).surjective ⟨x, hx⟩
        fin_cases j
        · left; exact (congrArg Subtype.val hj).symm
        · right; left; exact (congrArg Subtype.val hj).symm
        · right; right; exact (congrArg Subtype.val hj).symm
      · rintro (rfl | rfl | rfl)
        · exact orderEmbOfFin_mem C hr ⟨0, by omega⟩
        · exact orderEmbOfFin_mem C hr ⟨1, by omega⟩
        · exact orderEmbOfFin_mem C hr ⟨2, by omega⟩
    have hc₀_ne : z' c₀ ≠ 0 := (mem_filter.1 (orderEmbOfFin_mem C hr ⟨0, by omega⟩)).2
    have hnot0 : c₀ ∉ ({c₁, c₂} : Finset (Fin 7)) := by
      simp [hc01.ne, (hc01.trans hc12).ne]
    have eq0 := hsum_C 0 h0R
    have eq1 := hsum_C i₁ (orderEmbOfFin_mem R _ ⟨1, by omega⟩)
    have eq2 := hsum_C i₂ (orderEmbOfFin_mem R _ ⟨2, by omega⟩)
    rw [hC3, sum_insert hnot0, sum_pair hc12.ne, sub_zero, sub_zero, sub_zero] at eq0
    rw [hC3, sum_insert hnot0, sum_pair hc12.ne] at eq1 eq2
    have hD : det3L (row c₀) (row c₁) (row c₂)
        (row (c₀ - i₁)) (row (c₁ - i₁)) (row (c₂ - i₁))
        (row (c₀ - i₂)) (row (c₁ - i₂)) (row (c₂ - i₂)) * z' c₀ = 0 := by
      dsimp only [det3L]
      linear_combination
        (row (c₁ - i₁) * row (c₂ - i₂) - row (c₂ - i₁) * row (c₁ - i₂)) * eq0 -
        (row c₁ * row (c₂ - i₂) - row c₂ * row (c₁ - i₂)) * eq1 +
        (row c₁ * row (c₂ - i₁) - row c₂ * row (c₁ - i₁)) * eq2
    exact (mul_eq_zero.1 hD).elim (h3 i₁ hi1_pos i₂ hi12 c₀ c₁ hc01 c₂ hc12) hc₀_ne

/-- **Unitary complementary-minor `7 × 7` circulant MDS theorem**:
if `M i j = row (j - i)` over an integral domain `L` with an involutive ring automorphism `conj`
satisfies `M M† = c · I` (`c ≠ 0`) and all `≤ 3 × 3` submatrices containing row `0`
have nonzero determinant, then every nonzero `u : Fin 7 → L` satisfies
`|supp u| + |supp (Mᵀ *ᵥ u)| ≥ 8`. -/
theorem circ7_weight_ge_eight_of_unitary_halfDet {L : Type*} [CommRing L] [IsDomain L]
    [DecidableEq L]
    (conj : L → L) (hconj_zero : conj 0 = 0)
    (hconj_add : ∀ x y, conj (x + y) = conj x + conj y)
    (hconj_mul : ∀ x y, conj (x * y) = conj x * conj y)
    (hconj_conj : ∀ x, conj (conj x) = x)
    (c : L) (hc0 : c ≠ 0)
    (row : Fin 7 → L)
    (hunit : ∀ i j : Fin 7, ∑ l : Fin 7, row (l - i) * conj (row (l - j)) = if i = j then c else 0)
    (h1 : ∀ c₀ : Fin 7, row c₀ ≠ 0)
    (h2 : ∀ i₁ : Fin 7, 0 < i₁ → ∀ c₀ : Fin 7, ∀ c₁ : Fin 7, c₀ < c₁ →
      det2L (row c₀) (row c₁) (row (c₀ - i₁)) (row (c₁ - i₁)) ≠ 0)
    (h3 : ∀ i₁ : Fin 7, 0 < i₁ → ∀ i₂ : Fin 7, i₁ < i₂ →
      ∀ c₀ : Fin 7, ∀ c₁ : Fin 7, c₀ < c₁ → ∀ c₂ : Fin 7, c₁ < c₂ →
        det3L (row c₀) (row c₁) (row c₂)
          (row (c₀ - i₁)) (row (c₁ - i₁)) (row (c₂ - i₁))
          (row (c₀ - i₂)) (row (c₁ - i₂)) (row (c₂ - i₂)) ≠ 0)
    (u : Fin 7 → L) (hu0 : u ≠ 0) :
    8 ≤ (univ.filter (fun i : Fin 7 => u i ≠ 0)).card +
      (univ.filter (fun j : Fin 7 => ∑ i : Fin 7, row (j - i) * u i ≠ 0)).card := by
  have hconj_sum : ∀ (s : Finset (Fin 7)) (f : Fin 7 → L),
      conj (∑ x ∈ s, f x) = ∑ x ∈ s, conj (f x) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simpa using hconj_zero
    | insert a s ha ih => rw [sum_insert ha, hconj_add, ih, sum_insert ha]
  have hconj_eq_zero : ∀ x : L, conj x = 0 ↔ x = 0 := fun x =>
    ⟨fun h => by rw [← hconj_conj x, h, hconj_zero], fun h => h ▸ hconj_zero⟩
  set v : Fin 7 → L := fun j => ∑ i : Fin 7, row (j - i) * u i
  by_contra hlt
  push Not at hlt
  have hlt' : (univ.filter (fun i : Fin 7 => u i ≠ 0)).card +
      (univ.filter (fun j : Fin 7 => v j ≠ 0)).card < 8 := hlt
  by_cases hu3 : (univ.filter (fun i : Fin 7 => u i ≠ 0)).card ≤ 3
  · have hcompl : (univ.filter (fun j : Fin 7 => ∑ i : Fin 7, row (j - i) * u i = 0)).card =
        7 - (univ.filter (fun j : Fin 7 => v j ≠ 0)).card := by
      have htot : (univ.filter (fun j : Fin 7 => v j = 0)).card +
          (univ.filter (fun j : Fin 7 => v j ≠ 0)).card = 7 := by
        rw [← card_union_of_disjoint (disjoint_filter.2 fun _ _ h1 h2 => h2 h1)]
        have hun : univ.filter (fun j : Fin 7 => v j = 0) ∪
            univ.filter (fun j : Fin 7 => v j ≠ 0) = univ := by
          ext j; simp [em]
        rw [hun, card_univ, Fintype.card_fin]
      exact (show (univ.filter (fun j : Fin 7 => v j = 0)).card =
        7 - (univ.filter (fun j : Fin 7 => v j ≠ 0)).card by omega)
    exact circ7_no_small_transpose_kernel row h1 h2 h3 u hu0 hu3 (by omega)
  · -- Case 2: `|supp v| ≤ 3`. Invert via `M *ᵥ conj v = c • conj u`.
    have hv3 : (univ.filter (fun j : Fin 7 => v j ≠ 0)).card ≤ 3 := by omega
    have hinv : ∀ i : Fin 7, ∑ j : Fin 7, row (j - i) * conj (v j) = c * conj (u i) := fun i => by
      have h1' : ∑ j : Fin 7, row (j - i) * conj (v j) =
          ∑ l : Fin 7, (∑ j : Fin 7, row (j - i) * conj (row (j - l))) * conj (u l) := by
        calc ∑ j : Fin 7, row (j - i) * conj (v j)
            = ∑ j : Fin 7, ∑ l : Fin 7, row (j - i) * conj (row (j - l)) * conj (u l) := by
              refine sum_congr rfl fun j _ => ?_
              rw [show v j = ∑ l : Fin 7, row (j - l) * u l from rfl, hconj_sum, mul_sum]
              refine sum_congr rfl fun l _ => by rw [hconj_mul, mul_assoc]
          _ = ∑ l : Fin 7, ∑ j : Fin 7, row (j - i) * conj (row (j - l)) * conj (u l) := sum_comm
          _ = ∑ l : Fin 7, (∑ j : Fin 7, row (j - i) * conj (row (j - l))) * conj (u l) :=
              sum_congr rfl fun l _ => (sum_mul ..).symm
      rw [h1']
      simp_rw [hunit i]
      rw [sum_eq_single i]
      · simp
      · intro l _ hli; simp [Ne.symm hli]
      · simp
    let z : Fin 7 → L := fun j => conj (v j)
    have hz0 : z ≠ 0 := by
      intro hz
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hu0
      have hi := hinv i₀
      have hzero : ∑ j : Fin 7, row (j - i₀) * z j = 0 := by simp [hz]
      rw [hzero] at hi
      exact (mul_eq_zero.1 hi.symm).elim hc0 (fun h => hi₀ ((hconj_eq_zero _).1 h))
    have hsupp_z : (univ.filter (fun j : Fin 7 => z j ≠ 0)).card =
        (univ.filter (fun j : Fin 7 => v j ≠ 0)).card := by
      congr 1; ext j; simp [z, hconj_eq_zero]
    have hzeros_z : (univ.filter (fun i : Fin 7 => ∑ j : Fin 7, row (j - i) * z j = 0)).card =
        7 - (univ.filter (fun i : Fin 7 => u i ≠ 0)).card := by
      have heq : univ.filter (fun i : Fin 7 => ∑ j : Fin 7, row (j - i) * z j = 0) =
          univ.filter (fun i : Fin 7 => u i = 0) := by
        ext i
        simp only [mem_filter, mem_univ, true_and, z, hinv i]
        constructor
        · intro h; exact (hconj_eq_zero _).1 ((mul_eq_zero.1 h).resolve_left hc0)
        · intro h; rw [h, hconj_zero, mul_zero]
      rw [heq]
      have htot : (univ.filter (fun i : Fin 7 => u i = 0)).card +
          (univ.filter (fun i : Fin 7 => u i ≠ 0)).card = 7 := by
        rw [← card_union_of_disjoint (disjoint_filter.2 fun _ _ h1 h2 => h2 h1)]
        have hun : univ.filter (fun i : Fin 7 => u i = 0) ∪
            univ.filter (fun i : Fin 7 => u i ≠ 0) = univ := by
          ext i; simp [em]
        rw [hun, card_univ, Fintype.card_fin]
      omega
    exact circ7_no_small_mulVec_kernel row h1 h2 h3 z hz0 (by omega) (by omega)

/-- Build a self-dual `14`-qudit symplectic subspace of minimum weight `≥ 8` over an odd prime
power field `K` from a `7 × 7` Hermitian-unitary circulant MDS matrix (`M M† = -I`) over
`QuadExtF K r`. -/
theorem exists_selfDualSympF_fourteen_of_quadExtFCircUnitMDS
    {K : Type*} [Field K] [DecidableEq K] {r : K}
    (hr : ∀ a : K, a * a ≠ r)
    (row : Fin 7 → QuadExtF K r)
    (hunit : ∀ i j : Fin 7,
      ∑ l : Fin 7, row (l - i) * (row (l - j)).conj = if i = j then -1 else 0)
    (h1 : ∀ c₀ : Fin 7, row c₀ ≠ 0)
    (h2 : ∀ i₁ : Fin 7, 0 < i₁ → ∀ c₀ : Fin 7, ∀ c₁ : Fin 7, c₀ < c₁ →
      det2L (row c₀) (row c₁) (row (c₀ - i₁)) (row (c₁ - i₁)) ≠ 0)
    (h3 : ∀ i₁ : Fin 7, 0 < i₁ → ∀ i₂ : Fin 7, i₁ < i₂ →
      ∀ c₀ : Fin 7, ∀ c₁ : Fin 7, c₀ < c₁ → ∀ c₂ : Fin 7, c₁ < c₂ →
        det3L (row c₀) (row c₁) (row c₂)
          (row (c₀ - i₁)) (row (c₁ - i₁)) (row (c₂ - i₁))
          (row (c₀ - i₂)) (row (c₁ - i₂)) (row (c₂ - i₂)) ≠ 0) :
    ∃ W : Submodule K (Symp (Fin 14) K),
      Symp.IsIsotropic W ∧ finrank K W = 14 ∧ ∀ v ∈ W, v ≠ 0 → 8 ≤ Symp.weight v := by
  let _ : Field (QuadExtF K r) := QuadExtF.fieldOfNonSquare hr
  let M : Matrix (Fin 7) (Fin 7) (QuadExtF K r) := Matrix.of fun i j => row (j - i)
  let toSymp : (Fin 7 → QuadExtF K r) →ₗ[K] Symp (Fin 7 ⊕ Fin 7) K :=
    { toFun := fun u =>
        Symp.mk
          (Sum.elim (fun i => (u i).re) (fun j => (Mᵀ.mulVec u j).re))
          (Sum.elim (fun i => (u i).im) (fun j => (Mᵀ.mulVec u j).im))
      map_add' := fun u₁ u₂ => by
        refine Symp.ext_xz ?_ ?_ <;> funext s <;> cases s <;>
          simp [Matrix.mulVec_add, QuadExtF.add_re, QuadExtF.add_im]
      map_smul' := fun c u => by
        refine Symp.ext_xz ?_ ?_ <;> funext s <;> cases s with
        | inl i => simp [QuadExtF.smul_re, QuadExtF.smul_im]
        | inr j =>
          have hsmul : ∀ (x y : QuadExtF K r), x * (c • y) = c • (x * y) := fun x y => by
            ext <;> (simp; ring)
          have hmv : Mᵀ.mulVec (c • u) j = c • Mᵀ.mulVec u j := by
            simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, hsmul, ← Finset.smul_sum]
          simp [hmv, QuadExtF.smul_re, QuadExtF.smul_im] }
  have hinj : Function.Injective toSymp := by
    intro u₁ u₂ heq
    funext i
    have hx := congrFun (congrArg Symp.x heq) (Sum.inl i)
    have hz := congrFun (congrArg Symp.z heq) (Sum.inl i)
    exact QuadExtF.ext hx hz
  have hiso : Symp.IsIsotropic (LinearMap.range toSymp) := by
    rintro _ ⟨u₁, rfl⟩ _ ⟨u₂, rfl⟩
    change Symp.z (toSymp u₂) ⬝ᵥ Symp.x (toSymp u₁) -
        Symp.x (toSymp u₂) ⬝ᵥ Symp.z (toSymp u₁) = 0
    have hsplit : Symp.z (toSymp u₂) ⬝ᵥ Symp.x (toSymp u₁) -
        Symp.x (toSymp u₂) ⬝ᵥ Symp.z (toSymp u₁) =
        (∑ i : Fin 7, ((u₁ i).re * (u₂ i).im - (u₁ i).im * (u₂ i).re)) +
        (∑ j : Fin 7, ((Mᵀ.mulVec u₁ j).re * (Mᵀ.mulVec u₂ j).im -
          (Mᵀ.mulVec u₁ j).im * (Mᵀ.mulVec u₂ j).re)) := by
      simp only [toSymp, LinearMap.coe_mk, AddHom.coe_mk, Symp.x_mk, Symp.z_mk, dotProduct,
        Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_sub_distrib]
      have hm1 : ∑ i : Fin 7, (u₂ i).im * (u₁ i).re = ∑ i : Fin 7, (u₁ i).re * (u₂ i).im :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      have hm2 : ∑ i : Fin 7, (u₂ i).re * (u₁ i).im = ∑ i : Fin 7, (u₁ i).im * (u₂ i).re :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      have hm3 : ∑ j : Fin 7, (Mᵀ.mulVec u₂ j).im * (Mᵀ.mulVec u₁ j).re =
          ∑ j : Fin 7, (Mᵀ.mulVec u₁ j).re * (Mᵀ.mulVec u₂ j).im :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      have hm4 : ∑ j : Fin 7, (Mᵀ.mulVec u₂ j).re * (Mᵀ.mulVec u₁ j).im =
          ∑ j : Fin 7, (Mᵀ.mulVec u₁ j).im * (Mᵀ.mulVec u₂ j).re :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [hm1, hm2, hm3, hm4]; ring
    rw [hsplit]
    have hsum1 : ∑ i : Fin 7, ((u₁ i).re * (u₂ i).im - (u₁ i).im * (u₂ i).re) =
        -(∑ i : Fin 7, u₁ i * (u₂ i).conj).im := by
      rw [QuadExtF.sum_im, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [QuadExtF.mul_conj_im]; ring
    have hsum2 : ∑ j : Fin 7,
        ((Mᵀ.mulVec u₁ j).re * (Mᵀ.mulVec u₂ j).im -
          (Mᵀ.mulVec u₁ j).im * (Mᵀ.mulVec u₂ j).re) =
        -(∑ j : Fin 7, Mᵀ.mulVec u₁ j * (Mᵀ.mulVec u₂ j).conj).im := by
      rw [QuadExtF.sum_im, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [QuadExtF.mul_conj_im]; ring
    have hinner : ∑ j : Fin 7, Mᵀ.mulVec u₁ j * (Mᵀ.mulVec u₂ j).conj =
        -(∑ i : Fin 7, u₁ i * (u₂ i).conj) := by
      calc ∑ j : Fin 7, Mᵀ.mulVec u₁ j * (Mᵀ.mulVec u₂ j).conj
          = ∑ j : Fin 7, (∑ i : Fin 7, M i j * u₁ i) *
              (∑ l : Fin 7, (M l j).conj * (u₂ l).conj) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, QuadExtF.conj_sum,
              QuadExtF.conj_mul]
        _ = ∑ i : Fin 7, ∑ l : Fin 7,
              (∑ j : Fin 7, M i j * (M l j).conj) * (u₁ i * (u₂ l).conj) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => ?_
            refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ i : Fin 7, ∑ l : Fin 7,
              (if i = l then (-1 : QuadExtF K r) else 0) * (u₁ i * (u₂ l).conj) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
            have hu := hunit i l
            simpa [M] using congrArg (· * (u₁ i * (u₂ l).conj)) hu
        _ = -(∑ i : Fin 7, u₁ i * (u₂ i).conj) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_eq_single i]
            · simp
            · intro l _ hli; simp [Ne.symm hli]
            · simp
    rw [hsum1, hsum2, hinner, QuadExtF.neg_im, neg_neg, neg_add_cancel]
  have hdim_dom : finrank K (Fin 7 → QuadExtF K r) = 14 := by
    have : Module.Finite K (QuadExtF K r) :=
      Module.Finite.equiv (QuadExtF.linearEquivProd (K := K) (r := r)).symm
    rw [Module.finrank_pi_fintype,
      Finset.sum_congr rfl (fun _ _ => (QuadExtF.linearEquivProd (K := K) (r := r)).finrank_eq)]
    simp [Module.finrank_prod]
  have hwt : ∀ v ∈ LinearMap.range toSymp, v ≠ 0 → 8 ≤ Symp.weight v := by
    rintro _ ⟨u, rfl⟩ hne
    have hu0 : u ≠ 0 := fun h0 => hne (by simp [h0])
    have h8 := circ7_weight_ge_eight_of_unitary_halfDet QuadExtF.conj QuadExtF.conj_zero
      QuadExtF.conj_add QuadExtF.conj_mul (fun x => by ext <;> simp [QuadExtF.conj])
      (-1) (by intro h; have := congrArg QuadExtF.re h; simp at this)
      row hunit h1 h2 h3 u hu0
    have hsupp_eq : Symp.weight (toSymp u) =
        (univ.filter (fun i : Fin 7 => u i ≠ 0)).card +
        (univ.filter (fun j : Fin 7 => ∑ i : Fin 7, row (j - i) * u i ≠ 0)).card := by
      simp only [Symp.weight, Symp.support]
      rw [Finset.card_filter, Fintype.sum_sum_type, Finset.card_filter, Finset.card_filter]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        have hiff : (toSymp u (Sum.inl (Sum.inl i)) ≠ 0 ∨ toSymp u (Sum.inr (Sum.inl i)) ≠ 0) ↔
            u i ≠ 0 := by
          simpa [toSymp, Symp.mk] using (QuadExtF.ne_zero_iff (u i)).symm
        by_cases hu : u i = 0
        · have hnot : ¬ (toSymp u (Sum.inl (Sum.inl i)) ≠ 0 ∨
              toSymp u (Sum.inr (Sum.inl i)) ≠ 0) := fun h => hiff.1 h hu
          simp [hu, hnot]
        · have hpos : toSymp u (Sum.inl (Sum.inl i)) ≠ 0 ∨
              toSymp u (Sum.inr (Sum.inl i)) ≠ 0 := hiff.2 hu
          simp [hu, hpos]
      · refine Finset.sum_congr rfl fun j _ => ?_
        have hmv : Mᵀ.mulVec u j = ∑ i : Fin 7, row (j - i) * u i := by
          simp [Matrix.mulVec, dotProduct, M]
        have hiff : (toSymp u (Sum.inl (Sum.inr j)) ≠ 0 ∨ toSymp u (Sum.inr (Sum.inr j)) ≠ 0) ↔
            ∑ i : Fin 7, row (j - i) * u i ≠ 0 := by
          simpa [toSymp, Symp.mk, hmv] using (QuadExtF.ne_zero_iff (Mᵀ.mulVec u j)).symm
        by_cases hu : ∑ i : Fin 7, row (j - i) * u i = 0
        · have hnot : ¬ (toSymp u (Sum.inl (Sum.inr j)) ≠ 0 ∨
              toSymp u (Sum.inr (Sum.inr j)) ≠ 0) := fun h => hiff.1 h hu
          simp [hu, hnot]
        · have hpos : toSymp u (Sum.inl (Sum.inr j)) ≠ 0 ∨
              toSymp u (Sum.inr (Sum.inr j)) ≠ 0 := hiff.2 hu
          simp [hu, hpos]
    omega
  let eIdx : Fin 7 ⊕ Fin 7 ≃ Fin 14 := Fintype.equivOfCardEq (by decide)
  obtain ⟨W', hiso', hdim', hwt'⟩ := EvenFieldStabCode.exists_selfDualSympF_equiv eIdx
    (LinearMap.range toSymp) hiso
    (by rw [LinearMap.finrank_range_of_inj hinj, hdim_dom, Fintype.card_sum, Fintype.card_fin]) hwt
  exact ⟨W', hiso', by simpa using hdim', hwt'⟩

/-- Build a self-dual `14`-qudit symplectic subspace of minimum weight `≥ 8` over a characteristic-2
field `K` from a `7 × 7` Hermitian-unitary circulant MDS matrix (`M M† = I`) over
`ArtinSchreier K c`. -/
theorem exists_selfDualSympF_fourteen_of_artinSchreierCircUnitMDS
    {K : Type*} [Field K] [CharP K 2] [DecidableEq K] {c : K}
    (hc : ∀ a : K, a * a + a ≠ c)
    (row : Fin 7 → ArtinSchreier K c)
    (hunit : ∀ i j : Fin 7,
      ∑ l : Fin 7, row (l - i) * (row (l - j)).conj = if i = j then 1 else 0)
    (h1 : ∀ c₀ : Fin 7, row c₀ ≠ 0)
    (h2 : ∀ i₁ : Fin 7, 0 < i₁ → ∀ c₀ : Fin 7, ∀ c₁ : Fin 7, c₀ < c₁ →
      det2L (row c₀) (row c₁) (row (c₀ - i₁)) (row (c₁ - i₁)) ≠ 0)
    (h3 : ∀ i₁ : Fin 7, 0 < i₁ → ∀ i₂ : Fin 7, i₁ < i₂ →
      ∀ c₀ : Fin 7, ∀ c₁ : Fin 7, c₀ < c₁ → ∀ c₂ : Fin 7, c₁ < c₂ →
        det3L (row c₀) (row c₁) (row c₂)
          (row (c₀ - i₁)) (row (c₁ - i₁)) (row (c₂ - i₁))
          (row (c₀ - i₂)) (row (c₁ - i₂)) (row (c₂ - i₂)) ≠ 0) :
    ∃ W : Submodule K (Symp (Fin 14) K),
      Symp.IsIsotropic W ∧ finrank K W = 14 ∧ ∀ v ∈ W, v ≠ 0 → 8 ≤ Symp.weight v := by
  let _ : Field (ArtinSchreier K c) := ArtinSchreier.fieldOfIrred hc
  let M : Matrix (Fin 7) (Fin 7) (ArtinSchreier K c) := Matrix.of fun i j => row (j - i)
  let toSymp : (Fin 7 → ArtinSchreier K c) →ₗ[K] Symp (Fin 7 ⊕ Fin 7) K :=
    { toFun := fun u =>
        Symp.mk
          (Sum.elim (fun i => (u i).re) (fun j => (Mᵀ.mulVec u j).re))
          (Sum.elim (fun i => (u i).im) (fun j => (Mᵀ.mulVec u j).im))
      map_add' := fun u₁ u₂ => by
        refine Symp.ext_xz ?_ ?_ <;> funext s <;> cases s <;>
          simp [Matrix.mulVec_add, ArtinSchreier.add_re, ArtinSchreier.add_im]
      map_smul' := fun s u => by
        refine Symp.ext_xz ?_ ?_ <;> funext q <;> cases q with
        | inl i => simp [ArtinSchreier.smul_re, ArtinSchreier.smul_im]
        | inr j =>
          have hsmul : ∀ (x y : ArtinSchreier K c), x * (s • y) = s • (x * y) := fun x y => by
            ext <;> (simp; ring)
          have hmv : Mᵀ.mulVec (s • u) j = s • Mᵀ.mulVec u j := by
            simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, hsmul, ← Finset.smul_sum]
          simp [hmv, ArtinSchreier.smul_re, ArtinSchreier.smul_im] }
  have hinj : Function.Injective toSymp := by
    intro u₁ u₂ heq
    funext i
    have hx := congrFun (congrArg Symp.x heq) (Sum.inl i)
    have hz := congrFun (congrArg Symp.z heq) (Sum.inl i)
    exact ArtinSchreier.ext hx hz
  have hiso : Symp.IsIsotropic (LinearMap.range toSymp) := by
    rintro _ ⟨u₁, rfl⟩ _ ⟨u₂, rfl⟩
    change Symp.z (toSymp u₂) ⬝ᵥ Symp.x (toSymp u₁) -
        Symp.x (toSymp u₂) ⬝ᵥ Symp.z (toSymp u₁) = 0
    have hsplit : Symp.z (toSymp u₂) ⬝ᵥ Symp.x (toSymp u₁) -
        Symp.x (toSymp u₂) ⬝ᵥ Symp.z (toSymp u₁) =
        (∑ i : Fin 7, ((u₁ i).re * (u₂ i).im - (u₁ i).im * (u₂ i).re)) +
        (∑ j : Fin 7, ((Mᵀ.mulVec u₁ j).re * (Mᵀ.mulVec u₂ j).im -
          (Mᵀ.mulVec u₁ j).im * (Mᵀ.mulVec u₂ j).re)) := by
      simp only [toSymp, LinearMap.coe_mk, AddHom.coe_mk, Symp.x_mk, Symp.z_mk, dotProduct,
        Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_sub_distrib]
      have hm1 : ∑ i : Fin 7, (u₂ i).im * (u₁ i).re = ∑ i : Fin 7, (u₁ i).re * (u₂ i).im :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      have hm2 : ∑ i : Fin 7, (u₂ i).re * (u₁ i).im = ∑ i : Fin 7, (u₁ i).im * (u₂ i).re :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      have hm3 : ∑ j : Fin 7, (Mᵀ.mulVec u₂ j).im * (Mᵀ.mulVec u₁ j).re =
          ∑ j : Fin 7, (Mᵀ.mulVec u₁ j).re * (Mᵀ.mulVec u₂ j).im :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      have hm4 : ∑ j : Fin 7, (Mᵀ.mulVec u₂ j).re * (Mᵀ.mulVec u₁ j).im =
          ∑ j : Fin 7, (Mᵀ.mulVec u₁ j).im * (Mᵀ.mulVec u₂ j).re :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [hm1, hm2, hm3, hm4]; ring
    rw [hsplit]
    have hsum1 : ∑ i : Fin 7, ((u₁ i).re * (u₂ i).im - (u₁ i).im * (u₂ i).re) =
        (∑ i : Fin 7, u₁ i * (u₂ i).conj).im := by
      rw [ArtinSchreier.sum_im]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ArtinSchreier.mul_conj_im, CharTwo.sub_eq_add, CharTwo.sub_eq_add, add_comm]
    have hsum2 : ∑ j : Fin 7,
        ((Mᵀ.mulVec u₁ j).re * (Mᵀ.mulVec u₂ j).im -
          (Mᵀ.mulVec u₁ j).im * (Mᵀ.mulVec u₂ j).re) =
        (∑ j : Fin 7, Mᵀ.mulVec u₁ j * (Mᵀ.mulVec u₂ j).conj).im := by
      rw [ArtinSchreier.sum_im]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ArtinSchreier.mul_conj_im, CharTwo.sub_eq_add, CharTwo.sub_eq_add, add_comm]
    have hinner : ∑ j : Fin 7, Mᵀ.mulVec u₁ j * (Mᵀ.mulVec u₂ j).conj =
        ∑ i : Fin 7, u₁ i * (u₂ i).conj := by
      calc ∑ j : Fin 7, Mᵀ.mulVec u₁ j * (Mᵀ.mulVec u₂ j).conj
          = ∑ j : Fin 7, (∑ i : Fin 7, M i j * u₁ i) *
              (∑ l : Fin 7, (M l j).conj * (u₂ l).conj) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, ArtinSchreier.conj_sum,
              ArtinSchreier.conj_mul]
        _ = ∑ i : Fin 7, ∑ l : Fin 7,
              (∑ j : Fin 7, M i j * (M l j).conj) * (u₁ i * (u₂ l).conj) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => ?_
            refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ i : Fin 7, ∑ l : Fin 7,
              (if i = l then (1 : ArtinSchreier K c) else 0) * (u₁ i * (u₂ l).conj) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
            have hu := hunit i l
            simpa [M] using congrArg (· * (u₁ i * (u₂ l).conj)) hu
        _ = ∑ i : Fin 7, u₁ i * (u₂ i).conj := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_eq_single i]
            · simp
            · intro l _ hli; simp [Ne.symm hli]
            · simp
    rw [hsum1, hsum2, hinner, CharTwo.add_self_eq_zero]
  have hdim_dom : finrank K (Fin 7 → ArtinSchreier K c) = 14 := by
    have : Module.Finite K (ArtinSchreier K c) :=
      Module.Finite.equiv (ArtinSchreier.linearEquivProd (K := K) (c := c)).symm
    rw [Module.finrank_pi_fintype, Finset.sum_congr rfl (fun _ _ =>
      (ArtinSchreier.linearEquivProd (K := K) (c := c)).finrank_eq)]
    simp [Module.finrank_prod]
  have hwt : ∀ v ∈ LinearMap.range toSymp, v ≠ 0 → 8 ≤ Symp.weight v := by
    rintro _ ⟨u, rfl⟩ hne
    have hu0 : u ≠ 0 := fun h0 => hne (by simp [h0])
    have hconj_conj : ∀ x : ArtinSchreier K c, x.conj.conj = x := fun x => by
      ext
      · simp [ArtinSchreier.conj, add_assoc, CharTwo.add_self_eq_zero]
      · simp [ArtinSchreier.conj]
    have h8 := circ7_weight_ge_eight_of_unitary_halfDet ArtinSchreier.conj
      ArtinSchreier.conj_zero ArtinSchreier.conj_add ArtinSchreier.conj_mul hconj_conj
      1 one_ne_zero row hunit h1 h2 h3 u hu0
    have hsupp_eq : Symp.weight (toSymp u) =
        (univ.filter (fun i : Fin 7 => u i ≠ 0)).card +
        (univ.filter (fun j : Fin 7 => ∑ i : Fin 7, row (j - i) * u i ≠ 0)).card := by
      simp only [Symp.weight, Symp.support]
      rw [Finset.card_filter, Fintype.sum_sum_type, Finset.card_filter, Finset.card_filter]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        have hiff : (toSymp u (Sum.inl (Sum.inl i)) ≠ 0 ∨ toSymp u (Sum.inr (Sum.inl i)) ≠ 0) ↔
            u i ≠ 0 := by
          simpa [toSymp, Symp.mk] using (ArtinSchreier.ne_zero_iff (u i)).symm
        by_cases hu : u i = 0
        · have hnot : ¬ (toSymp u (Sum.inl (Sum.inl i)) ≠ 0 ∨
              toSymp u (Sum.inr (Sum.inl i)) ≠ 0) := fun h => hiff.1 h hu
          simp [hu, hnot]
        · have hpos : toSymp u (Sum.inl (Sum.inl i)) ≠ 0 ∨
              toSymp u (Sum.inr (Sum.inl i)) ≠ 0 := hiff.2 hu
          simp [hu, hpos]
      · refine Finset.sum_congr rfl fun j _ => ?_
        have hmv : Mᵀ.mulVec u j = ∑ i : Fin 7, row (j - i) * u i := by
          simp [Matrix.mulVec, dotProduct, M]
        have hiff : (toSymp u (Sum.inl (Sum.inr j)) ≠ 0 ∨ toSymp u (Sum.inr (Sum.inr j)) ≠ 0) ↔
            ∑ i : Fin 7, row (j - i) * u i ≠ 0 := by
          simpa [toSymp, Symp.mk, hmv] using (ArtinSchreier.ne_zero_iff (Mᵀ.mulVec u j)).symm
        by_cases hu : ∑ i : Fin 7, row (j - i) * u i = 0
        · have hnot : ¬ (toSymp u (Sum.inl (Sum.inr j)) ≠ 0 ∨
              toSymp u (Sum.inr (Sum.inr j)) ≠ 0) := fun h => hiff.1 h hu
          simp [hu, hnot]
        · have hpos : toSymp u (Sum.inl (Sum.inr j)) ≠ 0 ∨
              toSymp u (Sum.inr (Sum.inr j)) ≠ 0 := hiff.2 hu
          simp [hu, hpos]
    omega
  let eIdx : Fin 7 ⊕ Fin 7 ≃ Fin 14 := Fintype.equivOfCardEq (by decide)
  obtain ⟨W', hiso', hdim', hwt'⟩ := EvenFieldStabCode.exists_selfDualSympF_equiv eIdx
    (LinearMap.range toSymp) hiso
    (by rw [LinearMap.finrank_range_of_inj hinj, hdim_dom, Fintype.card_sum, Fintype.card_fin]) hwt
  exact ⟨W', hiso', by simpa using hdim', hwt'⟩

end Circ7UnitaryMDS

/-! ### Explicit `7 × 7` Hermitian-unitary circulant witnesses over `GF(25)`, `GF(49)`, `GF(64)`,
`GF(81)`, and `GF(121)` -/

section ConcreteFourteen

private abbrev GF25F' := QuadExtF (ZMod 5) 2

private def row14GF25 : Fin 7 → GF25F'
  | 0 => ⟨4, 3⟩ | 1 => ⟨4, 3⟩ | 2 => ⟨2, 4⟩ | 3 => ⟨1, 0⟩
  | 4 => ⟨0, 2⟩ | 5 => ⟨1, 0⟩ | 6 => ⟨2, 4⟩

private theorem row14GF25_unit :
    ∀ i j : Fin 7, ∑ l : Fin 7, row14GF25 (l - i) * (row14GF25 (l - j)).conj =
      if i = j then -1 else 0 := by decide +kernel

private theorem row14GF25_d1 : ∀ c₀ : Fin 7, row14GF25 c₀ ≠ 0 := by decide

private theorem row14GF25_d2 :
    ∀ i₁ : Fin 7, 0 < i₁ → ∀ c₀ : Fin 7, ∀ c₁ : Fin 7, c₀ < c₁ →
      det2L (row14GF25 c₀) (row14GF25 c₁)
        (row14GF25 (c₀ - i₁)) (row14GF25 (c₁ - i₁)) ≠ 0 := by decide +kernel

private theorem row14GF25_d3 :
    ∀ i₁ : Fin 7, 0 < i₁ → ∀ i₂ : Fin 7, i₁ < i₂ →
      ∀ c₀ : Fin 7, ∀ c₁ : Fin 7, c₀ < c₁ → ∀ c₂ : Fin 7, c₁ < c₂ →
        det3L (row14GF25 c₀) (row14GF25 c₁) (row14GF25 c₂)
          (row14GF25 (c₀ - i₁)) (row14GF25 (c₁ - i₁)) (row14GF25 (c₂ - i₁))
          (row14GF25 (c₀ - i₂)) (row14GF25 (c₁ - i₂)) (row14GF25 (c₂ - i₂)) ≠ 0 := by
  decide +kernel

private abbrev GF49F' := QuadExtF (ZMod 7) 3

private def row14GF49 : Fin 7 → GF49F'
  | 0 => ⟨6, 2⟩ | 1 => ⟨3, 3⟩ | 2 => ⟨5, 4⟩ | 3 => ⟨5, 2⟩
  | 4 => ⟨0, 1⟩ | 5 => ⟨1, 2⟩ | 6 => ⟨6, 2⟩

private theorem row14GF49_unit :
    ∀ i j : Fin 7, ∑ l : Fin 7, row14GF49 (l - i) * (row14GF49 (l - j)).conj =
      if i = j then -1 else 0 := by decide +kernel

private theorem row14GF49_d1 : ∀ c₀ : Fin 7, row14GF49 c₀ ≠ 0 := by decide

private theorem row14GF49_d2 :
    ∀ i₁ : Fin 7, 0 < i₁ → ∀ c₀ : Fin 7, ∀ c₁ : Fin 7, c₀ < c₁ →
      det2L (row14GF49 c₀) (row14GF49 c₁)
        (row14GF49 (c₀ - i₁)) (row14GF49 (c₁ - i₁)) ≠ 0 := by decide +kernel

private theorem row14GF49_d3 :
    ∀ i₁ : Fin 7, 0 < i₁ → ∀ i₂ : Fin 7, i₁ < i₂ →
      ∀ c₀ : Fin 7, ∀ c₁ : Fin 7, c₀ < c₁ → ∀ c₂ : Fin 7, c₁ < c₂ →
        det3L (row14GF49 c₀) (row14GF49 c₁) (row14GF49 c₂)
          (row14GF49 (c₀ - i₁)) (row14GF49 (c₁ - i₁)) (row14GF49 (c₂ - i₁))
          (row14GF49 (c₀ - i₂)) (row14GF49 (c₁ - i₂)) (row14GF49 (c₂ - i₂)) ≠ 0 := by
  decide +kernel

private abbrev GF64AS'' := ArtinSchreier EvenGF8 ⟨1⟩

private def row14GF64 : Fin 7 → GF64AS''
  | 0 => ⟨⟨1⟩, ⟨6⟩⟩ | 1 => ⟨⟨0⟩, ⟨1⟩⟩ | 2 => ⟨⟨6⟩, ⟨2⟩⟩ | 3 => ⟨⟨6⟩, ⟨0⟩⟩
  | 4 => ⟨⟨6⟩, ⟨7⟩⟩ | 5 => ⟨⟨1⟩, ⟨3⟩⟩ | 6 => ⟨⟨4⟩, ⟨7⟩⟩

private theorem row14GF64_unit :
    ∀ i j : Fin 7, ∑ l : Fin 7, row14GF64 (l - i) * (row14GF64 (l - j)).conj =
      if i = j then 1 else 0 := by decide +kernel

private theorem row14GF64_d1 : ∀ c₀ : Fin 7, row14GF64 c₀ ≠ 0 := by decide

private theorem row14GF64_d2 :
    ∀ i₁ : Fin 7, 0 < i₁ → ∀ c₀ : Fin 7, ∀ c₁ : Fin 7, c₀ < c₁ →
      det2L (row14GF64 c₀) (row14GF64 c₁)
        (row14GF64 (c₀ - i₁)) (row14GF64 (c₁ - i₁)) ≠ 0 := by decide +kernel

private theorem row14GF64_d3 :
    ∀ i₁ : Fin 7, 0 < i₁ → ∀ i₂ : Fin 7, i₁ < i₂ →
      ∀ c₀ : Fin 7, ∀ c₁ : Fin 7, c₀ < c₁ → ∀ c₂ : Fin 7, c₁ < c₂ →
        det3L (row14GF64 c₀) (row14GF64 c₁) (row14GF64 c₂)
          (row14GF64 (c₀ - i₁)) (row14GF64 (c₁ - i₁)) (row14GF64 (c₂ - i₁))
          (row14GF64 (c₀ - i₂)) (row14GF64 (c₁ - i₂)) (row14GF64 (c₂ - i₂)) ≠ 0 := by
  decide +kernel

private abbrev GF81F' := QuadExtF OddGF9 ⟨1, 1⟩

private def row14GF81 : Fin 7 → GF81F'
  | 0 => ⟨⟨1, 2⟩, ⟨2, 1⟩⟩ | 1 => ⟨⟨0, 1⟩, ⟨1, 1⟩⟩ | 2 => ⟨⟨2, 2⟩, ⟨1, 0⟩⟩
  | 3 => ⟨⟨1, 0⟩, ⟨1, 2⟩⟩ | 4 => ⟨⟨0, 1⟩, ⟨0, 1⟩⟩ | 5 => ⟨⟨1, 1⟩, ⟨0, 2⟩⟩
  | 6 => ⟨⟨0, 0⟩, ⟨0, 2⟩⟩

private theorem row14GF81_unit :
    ∀ i j : Fin 7, ∑ l : Fin 7, row14GF81 (l - i) * (row14GF81 (l - j)).conj =
      if i = j then -1 else 0 := by decide +kernel

private theorem row14GF81_d1 : ∀ c₀ : Fin 7, row14GF81 c₀ ≠ 0 := by decide

private theorem row14GF81_d2 :
    ∀ i₁ : Fin 7, 0 < i₁ → ∀ c₀ : Fin 7, ∀ c₁ : Fin 7, c₀ < c₁ →
      det2L (row14GF81 c₀) (row14GF81 c₁)
        (row14GF81 (c₀ - i₁)) (row14GF81 (c₁ - i₁)) ≠ 0 := by decide +kernel

private theorem row14GF81_d3 :
    ∀ i₁ : Fin 7, 0 < i₁ → ∀ i₂ : Fin 7, i₁ < i₂ →
      ∀ c₀ : Fin 7, ∀ c₁ : Fin 7, c₀ < c₁ → ∀ c₂ : Fin 7, c₁ < c₂ →
        det3L (row14GF81 c₀) (row14GF81 c₁) (row14GF81 c₂)
          (row14GF81 (c₀ - i₁)) (row14GF81 (c₁ - i₁)) (row14GF81 (c₂ - i₁))
          (row14GF81 (c₀ - i₂)) (row14GF81 (c₁ - i₂)) (row14GF81 (c₂ - i₂)) ≠ 0 := by
  decide +kernel

private theorem zmod11_nonSquare_two : ∀ a : ZMod 11, a * a ≠ (2 : ZMod 11) := by decide

private abbrev GF121F := QuadExtF (ZMod 11) 2

private def row14GF121 : Fin 7 → GF121F
  | 0 => ⟨6, 10⟩ | 1 => ⟨0, 7⟩ | 2 => ⟨0, 6⟩ | 3 => ⟨1, 8⟩
  | 4 => ⟨2, 8⟩ | 5 => ⟨3, 5⟩ | 6 => ⟨0, 1⟩

private theorem row14GF121_unit :
    ∀ i j : Fin 7, ∑ l : Fin 7, row14GF121 (l - i) * (row14GF121 (l - j)).conj =
      if i = j then -1 else 0 := by decide +kernel

private theorem row14GF121_d1 : ∀ c₀ : Fin 7, row14GF121 c₀ ≠ 0 := by decide

private theorem row14GF121_d2 :
    ∀ i₁ : Fin 7, 0 < i₁ → ∀ c₀ : Fin 7, ∀ c₁ : Fin 7, c₀ < c₁ →
      det2L (row14GF121 c₀) (row14GF121 c₁)
        (row14GF121 (c₀ - i₁)) (row14GF121 (c₁ - i₁)) ≠ 0 := by decide +kernel

private theorem row14GF121_d3 :
    ∀ i₁ : Fin 7, 0 < i₁ → ∀ i₂ : Fin 7, i₁ < i₂ →
      ∀ c₀ : Fin 7, ∀ c₁ : Fin 7, c₀ < c₁ → ∀ c₂ : Fin 7, c₁ < c₂ →
        det3L (row14GF121 c₀) (row14GF121 c₁) (row14GF121 c₂)
          (row14GF121 (c₀ - i₁)) (row14GF121 (c₁ - i₁)) (row14GF121 (c₂ - i₁))
          (row14GF121 (c₀ - i₂)) (row14GF121 (c₁ - i₂)) (row14GF121 (c₂ - i₂)) ≠ 0 := by
  decide +kernel

end ConcreteFourteen

end QuditStabAME

/-! ### Explicit `AME(14, q)` and `AME(13, q)` for `q ∈ {5, 7, 8, 9, 11}`, composite families,
and higher-length `Sh₀` bounds -/

namespace QCode

private theorem exists_ame_cast_fourteen {n d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂] (h : d₁ = d₂)
    (hQ : ∃ Q : QCode (Fin n → ZMod d₁), finrank ℂ Q = 1 ∧ Q.IsQuditPure (n / 2 + 1)) :
    ∃ Q : QCode (Fin n → ZMod d₂), finrank ℂ Q = 1 ∧ Q.IsQuditPure (n / 2 + 1) := by
  subst h; exact hQ

/-- **Existence of `AME(14, 5)` (`[[14, 0, 8]]₅`)**: constructed from a `7 × 7` palindromic
Hermitian-unitary circulant MDS code over `GF(25)`. -/
theorem exists_ame_fourteen_ququint :
    ∃ Q : QCode (Fin 14 → ZMod 5), finrank ℂ Q = 1 ∧ Q.IsQuditPure 8 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨W, hiso, hdim, hwt⟩ :=
    QuditStabAME.exists_selfDualSympF_fourteen_of_quadExtFCircUnitMDS
      QuditStabAME.zmod5_nonSquare_two QuditStabAME.row14GF25 QuditStabAME.row14GF25_unit
      QuditStabAME.row14GF25_d1 QuditStabAME.row14GF25_d2 QuditStabAME.row14GF25_d3
  exact QuditStabCode.exists_isQuditPure_of_selfDualSymp (by decide : Odd 5) W hiso
    (by simpa using hdim) hwt

/-- **Existence of `AME(13, 5)` (`((13, 1, 7))₅`)**: punctured from `AME(14, 5)`. -/
theorem exists_ame_thirteen_ququint :
    ∃ Q : QCode (Fin 13 → ZMod 5), finrank ℂ Q = 1 ∧ Q.IsQuditPure 7 :=
  exists_ame_pred_of_ame_even (δ := 6) exists_ame_fourteen_ququint

/-- **Existence of `AME(14, 7)` (`[[14, 0, 8]]₇`)**: constructed from a `7 × 7` Hermitian-unitary
circulant MDS code over `GF(49)`. -/
theorem exists_ame_fourteen_qusept :
    ∃ Q : QCode (Fin 14 → ZMod 7), finrank ℂ Q = 1 ∧ Q.IsQuditPure 8 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨W, hiso, hdim, hwt⟩ :=
    QuditStabAME.exists_selfDualSympF_fourteen_of_quadExtFCircUnitMDS
      QuditStabAME.zmod7_nonSquare_three QuditStabAME.row14GF49 QuditStabAME.row14GF49_unit
      QuditStabAME.row14GF49_d1 QuditStabAME.row14GF49_d2 QuditStabAME.row14GF49_d3
  exact QuditStabCode.exists_isQuditPure_of_selfDualSymp (by decide : Odd 7) W hiso
    (by simpa using hdim) hwt

/-- **Existence of `AME(13, 7)` (`((13, 1, 7))₇`)**: punctured from `AME(14, 7)`. -/
theorem exists_ame_thirteen_qusept :
    ∃ Q : QCode (Fin 13 → ZMod 7), finrank ℂ Q = 1 ∧ Q.IsQuditPure 7 :=
  exists_ame_pred_of_ame_even (δ := 6) exists_ame_fourteen_qusept

/-- **Existence of `AME(14, 8)` (`((14, 1, 8))₈`)**: constructed from a `7 × 7` Hermitian-unitary
circulant MDS code over `GF(64) = GF(8)[t]/(t² + t + 1)`. -/
theorem exists_ame_fourteen_quooct :
    ∃ Q : QCode (Fin 14 → ZMod 8), finrank ℂ Q = 1 ∧ Q.IsQuditPure 8 := by
  obtain ⟨W, hiso, hdim, hwt⟩ :=
    QuditStabAME.exists_selfDualSympF_fourteen_of_artinSchreierCircUnitMDS
      QuditStabAME.gf64_irred QuditStabAME.row14GF64 QuditStabAME.row14GF64_unit
      QuditStabAME.row14GF64_d1 QuditStabAME.row14GF64_d2 QuditStabAME.row14GF64_d3
  have hcard : Fintype.card QuditStabAME.EvenGF8 = 8 :=
    (Fintype.card_congr ⟨QuditStabAME.EvenGF8.val, QuditStabAME.EvenGF8.mk,
      fun _ => rfl, fun _ => rfl⟩).trans (Fintype.card_fin 8)
  exact exists_ame_cast_fourteen (n := 14) hcard
    (EvenFieldStabCode.exists_isQuditPure_of_selfDualSympF W hiso (by simpa using hdim) hwt)

/-- **Existence of `AME(13, 8)` (`((13, 1, 7))₈`)**: punctured from `AME(14, 8)`. -/
theorem exists_ame_thirteen_quooct :
    ∃ Q : QCode (Fin 13 → ZMod 8), finrank ℂ Q = 1 ∧ Q.IsQuditPure 7 :=
  exists_ame_pred_of_ame_even (δ := 6) exists_ame_fourteen_quooct

/-- **Existence of `AME(14, 9)` (`((14, 1, 8))₉`)**: constructed from a `7 × 7` Hermitian-unitary
circulant MDS code over `GF(81)`. -/
theorem exists_ame_fourteen_qunine :
    ∃ Q : QCode (Fin 14 → ZMod 9), finrank ℂ Q = 1 ∧ Q.IsQuditPure 8 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨W, hiso, hdim, hwt⟩ :=
    QuditStabAME.exists_selfDualSympF_fourteen_of_quadExtFCircUnitMDS
      QuditStabAME.gf9_nonSquare_11 QuditStabAME.row14GF81 QuditStabAME.row14GF81_unit
      QuditStabAME.row14GF81_d1 QuditStabAME.row14GF81_d2 QuditStabAME.row14GF81_d3
  have hcard : Fintype.card QuditStabAME.OddGF9 = 9 := by
    let e : QuditStabAME.OddGF9 ≃ ZMod 3 × ZMod 3 :=
      ⟨fun x => (x.re, x.im), fun p => ⟨p.1, p.2⟩, fun _ => rfl, fun _ => rfl⟩
    rw [Fintype.card_congr e, Fintype.card_prod, ZMod.card]
  exact exists_ame_cast_fourteen (n := 14) hcard
    (FieldStabCode.exists_isQuditPure_of_selfDualSympF (p := 3) (by decide) W hiso
      (by simpa using hdim) hwt)

/-- **Existence of `AME(13, 9)` (`((13, 1, 7))₉`)**: punctured from `AME(14, 9)`. -/
theorem exists_ame_thirteen_qunine :
    ∃ Q : QCode (Fin 13 → ZMod 9), finrank ℂ Q = 1 ∧ Q.IsQuditPure 7 :=
  exists_ame_pred_of_ame_even (δ := 6) exists_ame_fourteen_qunine

/-- **Existence of `AME(14, 11)` (`[[14, 0, 8]]₁₁`)**: constructed from a `7 × 7`
Hermitian-unitary circulant MDS code over `GF(121)`. -/
theorem exists_ame_fourteen_queleven :
    ∃ Q : QCode (Fin 14 → ZMod 11), finrank ℂ Q = 1 ∧ Q.IsQuditPure 8 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  obtain ⟨W, hiso, hdim, hwt⟩ :=
    QuditStabAME.exists_selfDualSympF_fourteen_of_quadExtFCircUnitMDS
      QuditStabAME.zmod11_nonSquare_two QuditStabAME.row14GF121 QuditStabAME.row14GF121_unit
      QuditStabAME.row14GF121_d1 QuditStabAME.row14GF121_d2 QuditStabAME.row14GF121_d3
  exact QuditStabCode.exists_isQuditPure_of_selfDualSymp (by decide : Odd 11) W hiso
    (by simpa using hdim) hwt

/-- **Existence of `AME(13, 11)` (`((13, 1, 7))₁₁`)**: punctured from `AME(14, 11)`. -/
theorem exists_ame_thirteen_queleven :
    ∃ Q : QCode (Fin 13 → ZMod 11), finrank ℂ Q = 1 ∧ Q.IsQuditPure 7 :=
  exists_ame_pred_of_ame_even (δ := 6) exists_ame_fourteen_queleven

private theorem exists_ame_fourteen_of_primePow_factors_ge_five_aux (d : ℕ) :
    ∀ [NeZero d],
      (∀ p : ℕ, p.Prime → p ∣ d → 5 ≤ p ^ (d.factorization p)) →
      ∃ Q : QCode (Fin 14 → ZMod d), finrank ℂ Q = 1 ∧ Q.IsQuditPure 8 := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro _ hfac
    by_cases hd1 : d = 1
    · subst hd1
      exact QCode.exists_ame_of_primePow_factors_ge (n := 14) (d := 1) fun p hp hpd =>
        absurd hpd hp.not_dvd_one
    · have hd2 : 2 ≤ d := by have := Nat.pos_of_ne_zero (NeZero.ne d); omega
      obtain ⟨p₀, hp₀, hp₀d⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
      set e := d.factorization p₀
      have he_pos : 0 < e := Nat.Prime.factorization_pos_of_dvd hp₀ (NeZero.ne d) hp₀d
      set a := p₀ ^ e
      have ha_dvd : a ∣ d := Nat.ordProj_dvd d p₀
      set b := d / a
      have hab_eq : d = a * b := (Nat.mul_div_cancel' ha_dvd).symm
      have ha_ne : a ≠ 0 := pow_ne_zero e hp₀.ne_zero
      have hb_ne : b ≠ 0 := fun h0 => NeZero.ne d (by rw [hab_eq, h0, mul_zero])
      have : NeZero a := ⟨ha_ne⟩
      have : NeZero b := ⟨hb_ne⟩
      have ha_ge : 5 ≤ a := hfac p₀ hp₀ hp₀d
      have hQa : ∃ Q : QCode (Fin 14 → ZMod a), finrank ℂ Q = 1 ∧ Q.IsQuditPure 8 := by
        by_cases h13 : 13 ≤ a
        · exact QCode.exists_ame_of_primePow_ge (n := 14) hp₀ he_pos (by omega)
        · have hcases : a = 5 ∨ a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 11 := by
            by_contra hnone
            push Not at hnone
            have h6_or_10_or_12 : a = 6 ∨ a = 10 ∨ a = 12 := by omega
            have hpp : IsPrimePow a := hp₀.isPrimePow.pow he_pos.ne'
            rcases h6_or_10_or_12 with h6 | h10 | h12
            · rw [h6] at hpp; exact absurd hpp (by decide)
            · rw [h10] at hpp; exact absurd hpp (by decide)
            · rw [h12] at hpp; exact absurd hpp (by decide)
          rcases hcases with h5 | h7 | h8 | h9 | h11
          · exact exists_ame_cast_fourteen (n := 14) h5.symm exists_ame_fourteen_ququint
          · exact exists_ame_cast_fourteen (n := 14) h7.symm exists_ame_fourteen_qusept
          · exact exists_ame_cast_fourteen (n := 14) h8.symm exists_ame_fourteen_quooct
          · exact exists_ame_cast_fourteen (n := 14) h9.symm exists_ame_fourteen_qunine
          · exact exists_ame_cast_fourteen (n := 14) h11.symm exists_ame_fourteen_queleven
      by_cases hb1 : b = 1
      · have hda : a = d := by rw [hab_eq, hb1, mul_one]
        exact exists_ame_cast_fourteen (n := 14) hda hQa
      · have ha_gt1 : 1 < a := one_lt_pow₀ hp₀.one_lt he_pos.ne'
        have hb_lt : b < d := by
          have hb_pos : 0 < b := Nat.pos_of_ne_zero hb_ne
          calc b = 1 * b := (one_mul b).symm
            _ < a * b := Nat.mul_lt_mul_of_pos_right ha_gt1 hb_pos
            _ = d := hab_eq.symm
        have hcop : Nat.Coprime a b := (Nat.coprime_ordCompl hp₀ (NeZero.ne d)).pow_left e
        have hfb : ∀ q : ℕ, q.Prime → q ∣ b → 5 ≤ q ^ (b.factorization q) := by
          intro q hq hqb
          have h := hfac q hq (hab_eq ▸ dvd_mul_of_dvd_right hqb a)
          have hnota : ¬ q ∣ a := fun hqa => hq.not_dvd_one (hcop ▸ Nat.dvd_gcd hqa hqb)
          have hfa0 : a.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hnota
          rw [hab_eq, Nat.factorization_mul ha_ne hb_ne, Finsupp.add_apply, hfa0, zero_add] at h
          exact h
        have hQb := ih b hb_lt hfb
        exact exists_ame_cast_fourteen (n := 14) hab_eq.symm (QCode.exists_isQuditPure_mul hQa hQb)

/-- **Composite existence of `AME(14, d)`**: a 14-qudit `AME(14, d)` state exists for every
positive integer `d` whose prime-power factors `p ^ e ∥ d` are all at least `5` (combining
`AME(14, 5)`, `AME(14, 7)`, `AME(14, 8)`, `AME(14, 9)`, `AME(14, 11)`, extended Reed–Solomon
`AME(14, q)` for prime powers `q ≥ 13`, and tensor-product closure). -/
theorem exists_ame_fourteen_of_primePow_factors_ge_five {d : ℕ} [NeZero d]
    (hfac : ∀ p : ℕ, p.Prime → p ∣ d → 5 ≤ p ^ (d.factorization p)) :
    ∃ Q : QCode (Fin 14 → ZMod d), finrank ℂ Q = 1 ∧ Q.IsQuditPure 8 :=
  exists_ame_fourteen_of_primePow_factors_ge_five_aux d hfac

/-- **`AME(14, q)` exists for every prime power `q = p ^ e ≥ 5`**. -/
theorem exists_ame_fourteen_of_primePow_ge_five {p e : ℕ} (hp : p.Prime) (h5 : 5 ≤ p ^ e) :
    haveI : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
    ∃ Q : QCode (Fin 14 → ZMod (p ^ e)), finrank ℂ Q = 1 ∧ Q.IsQuditPure 8 := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  refine exists_ame_fourteen_of_primePow_factors_ge_five fun q hq hqd => ?_
  have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow hqd)
  subst hqp
  rwa [hp.factorization_pow, Finsupp.single_eq_same]

/-- **Pure `((13, d, 7))_d` quantum MDS codes** exist for every `d ≥ 1` whose prime-power factors
are all at least `5` (by universal AME-to-MDS puncturing from `AME(14, d)`). -/
theorem exists_pure_quantumMDS_thirteen_of_primePow_factors_ge_five {d : ℕ} [NeZero d]
    (hfac : ∀ p : ℕ, p.Prime → p ∣ d → 5 ≤ p ^ (d.factorization p)) :
    ∃ Q : QCode (Fin 13 → ZMod d), finrank ℂ Q = d ∧ Q.IsQuditPure 7 :=
  exists_pure_pred_of_ame_even (δ := 6) (exists_ame_fourteen_of_primePow_factors_ge_five hfac)

/-- **Composite existence of `AME(13, d)`**: a 13-qudit `AME(13, d)` state exists for every
positive integer `d` whose prime-power factors `p ^ e ∥ d` are all at least `5`. -/
theorem exists_ame_thirteen_of_primePow_factors_ge_five {d : ℕ} [NeZero d]
    (hfac : ∀ p : ℕ, p.Prime → p ∣ d → 5 ≤ p ^ (d.factorization p)) :
    ∃ Q : QCode (Fin 13 → ZMod d), finrank ℂ Q = 1 ∧ Q.IsQuditPure 7 :=
  exists_ame_pred_of_ame_even (δ := 6) (exists_ame_fourteen_of_primePow_factors_ge_five hfac)

/-- **`AME(13, q)` exists for every prime power `q = p ^ e ≥ 5`**. -/
theorem exists_ame_thirteen_of_primePow_ge_five {p e : ℕ} (hp : p.Prime) (h5 : 5 ≤ p ^ e) :
    haveI : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
    ∃ Q : QCode (Fin 13 → ZMod (p ^ e)), finrank ℂ Q = 1 ∧ Q.IsQuditPure 7 := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  exact exists_ame_pred_of_ame_even (δ := 6) (exists_ame_fourteen_of_primePow_ge_five hp h5)

/-! ### Higher-length even `Sh₀` local-dimension bounds (`n = 16`, `n = 20`) -/

section HigherEvenShadow

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ} [NeZero d]

/-- **No 16-party AME state in local dimension `d ≤ 4` (`AME(16, d) ⇒ 5 ≤ d`)**
(Huber–Eltschka–Siewert–Gühne, arXiv:1708.06298, Theorem 10): `Sh₀ < 0` at `d = 2, 3, 4`, so
every `AME(16, d)` state with `d ≥ 2` requires `d ≥ 5`. -/
theorem five_le_dim_of_ame_sixteen (Q : QCode (ι → ZMod d)) (hd2 : 2 ≤ d)
    (hK : finrank ℂ Q = 1) (hp : Q.IsQuditPure 9) (hn : Fintype.card ι = 16) : 5 ≤ d := by
  have h := Q.ame_even_shadow_nonneg (δ := 8) hK hp hn
  by_contra hlt
  interval_cases d <;> norm_num [sum_range_succ, Nat.choose] at h

/-- **No 20-party AME state in local dimension `d ≤ 4` (`AME(20, d) ⇒ 5 ≤ d`)**
(Huber–Eltschka–Siewert–Gühne, arXiv:1708.06298, Theorem 10): `Sh₀ < 0` at `d = 2, 3, 4`, so
every `AME(20, d)` state with `d ≥ 2` requires `d ≥ 5`. -/
theorem five_le_dim_of_ame_twenty (Q : QCode (ι → ZMod d)) (hd2 : 2 ≤ d)
    (hK : finrank ℂ Q = 1) (hp : Q.IsQuditPure 11) (hn : Fintype.card ι = 20) : 5 ≤ d := by
  have h := Q.ame_even_shadow_nonneg (δ := 10) hK hp hn
  by_contra hlt
  interval_cases d <;> norm_num [sum_range_succ, Nat.choose] at h

end HigherEvenShadow

end QCode
