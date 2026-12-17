/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.GeneralizedHammingWeights
import FTQCLean.Classical.Singleton

/-!
# Locally recoverable codes and the Gopalan–Huang–Simitci–Yekhanin bound

A linear code has **locality** `r` (`LinearCode.HasLocality`) if every coordinate `i` has a
*repair group* `R ∋ i` of size at most `r + 1` such that the entry `cᵢ` of every codeword is
determined by the entries in `R \ {i}`: a codeword vanishing on `R \ {i}` vanishes at `i`.
Such codes are used in distributed storage, where a lost symbol is repaired from `r` others.

**The Singleton-like bound** (Gopalan, Huang, Simitci and Yekhanin, *On the locality of codeword
symbols*, IEEE Trans. Inf. Theory 58 (2012), Theorem 5; `LinearCode.lrc_bound`): an `[n, k, d]`
code with locality `r` satisfies

  `d ≤ n - k - ⌈k / r⌉ + 2`.

For `r ≥ k` this is the Singleton bound. The proof uses the rank function
`ρ(S) = k - dim {c ∈ C : c|_S = 0}`. It has `ρ(S ∪ T) ≤ ρ(S) + |T|`, and `ρ(S) < k` forces a
coordinate whose addition raises `ρ`. Adding a whole repair group `R` raises `ρ` by at most `r`
and `|S|` by one more than that, since the coordinate `i` comes for free. After `⌈k/r⌉ - 1` such
steps and single-coordinate steps up to `ρ(S) = k - 1`, we have a set `S` with
`|S| ≥ k - 1 + ⌈k/r⌉ - 1` on which some nonzero codeword vanishes.
-/

open Finset Module

namespace LinearCode

variable {K ι : Type*} [Field K]

/-- The words vanishing on `S`. -/
def van (S : Finset ι) : Submodule K (ι → K) where
  carrier := {x | ∀ i ∈ S, x i = 0}
  add_mem' hx hy i hi := by simp [hx i hi, hy i hi]
  zero_mem' _ _ := rfl
  smul_mem' c x hx i hi := by simp [hx i hi]

theorem mem_van {S : Finset ι} {x : ι → K} : x ∈ van S ↔ ∀ i ∈ S, x i = 0 := Iff.rfl

theorem finrank_van [Fintype ι] (S : Finset ι) :
    finrank K (van S : Submodule K (ι → K)) + #S = Fintype.card ι := by
  classical
  have : (van S : Submodule K (ι → K)) = supported Sᶜ := by
    ext x
    simp only [mem_van, mem_supported, mem_compl, not_not]
  rw [this, finrank_supported, card_compl]
  have := card_le_univ S
  omega

theorem van_union (S T : Finset ι) [DecidableEq ι] :
    (van (S ∪ T) : Submodule K (ι → K)) = van S ⊓ van T := by
  ext x
  simp only [mem_van, Submodule.mem_inf, mem_union]
  exact ⟨fun h => ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩,
    fun h i hi => hi.elim (h.1 i) (h.2 i)⟩

theorem van_anti {S T : Finset ι} (h : S ⊆ T) :
    (van T : Submodule K (ι → K)) ≤ van S :=
  fun _ hx i hi => hx i (h hi)

/-- The codewords vanishing on `S`. -/
def W (C : LinearCode K ι) (S : Finset ι) : Submodule K (ι → K) := C ⊓ van S

/-- The rank function `ρ(S) = k - dim W(S)`. -/
noncomputable def rho (C : LinearCode K ι) (S : Finset ι) : ℕ :=
  finrank K C - finrank K (W C S)

theorem finrank_W_le [Finite ι] (C : LinearCode K ι) (S : Finset ι) :
    finrank K (W C S) ≤ finrank K C := by
  cases nonempty_fintype ι
  exact Submodule.finrank_mono inf_le_left

theorem rho_le (C : LinearCode K ι) (S : Finset ι) : rho C S ≤ finrank K C :=
  Nat.sub_le _ _

theorem rho_mono [Finite ι] (C : LinearCode K ι) {S T : Finset ι} (h : S ⊆ T) :
    rho C S ≤ rho C T := by
  cases nonempty_fintype ι
  unfold rho
  have := Submodule.finrank_mono (inf_le_inf_left C (van_anti (K := K) h))
  have := finrank_W_le C T
  unfold W at *
  omega

/-- `ρ(S ∪ T) ≤ ρ(S) + |T|`. -/
theorem rho_union_le [Finite ι] [DecidableEq ι] (C : LinearCode K ι) (S T : Finset ι) :
    rho C (S ∪ T) ≤ rho C S + #T := by
  cases nonempty_fintype ι
  unfold rho
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (W C S) (van T)
  have h2 : W C S ⊓ van T = W C (S ∪ T) := by
    rw [W, W, van_union, inf_assoc]
  have h3 : finrank K ↥(W C S ⊔ van T) ≤ Fintype.card ι := by
    simpa using Submodule.finrank_le (W C S ⊔ van T)
  have h4 := finrank_van (K := K) T
  have h5 := finrank_W_le C S
  have h6 := finrank_W_le C (S ∪ T)
  rw [h2] at h1
  omega

theorem rho_univ [Fintype ι] (C : LinearCode K ι) : rho C univ = finrank K C := by
  have : W C univ = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    exact funext fun i => hx.2 i (mem_univ i)
  rw [rho, this, finrank_bot, Nat.sub_zero]

/-- If `ρ(S) < k`, some coordinate outside `S` raises `ρ`. -/
theorem exists_rho_lt [Finite ι] [DecidableEq ι] (C : LinearCode K ι) {S : Finset ι}
    (hS : rho C S < finrank K C) : ∃ i ∉ S, rho C S < rho C (insert i S) := by
  cases nonempty_fintype ι
  have hW : W C S ≠ ⊥ := fun h => by
    rw [rho, h, finrank_bot, Nat.sub_zero] at hS
    exact lt_irrefl _ hS
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hc0
  have hiS : i ∉ S := fun h => hi (hc.2 i h)
  refine ⟨i, hiS, ?_⟩
  have hlt : W C (insert i S) < W C S := by
    refine lt_of_le_of_ne (inf_le_inf_left C (van_anti (subset_insert i S))) fun h => ?_
    rw [← h] at hc
    exact hi (hc.2 i (mem_insert_self i S))
  have := Submodule.finrank_lt_finrank_of_lt hlt
  have := finrank_W_le C S
  unfold rho
  omega

/-- **Locality `r`**: every coordinate `i` has a repair group `R ∋ i` with `|R| ≤ r + 1` such
that every codeword vanishing on `R \ {i}` vanishes at `i`. -/
def HasLocality (C : LinearCode K ι) (r : ℕ) : Prop :=
  ∀ i, ∃ R : Finset ι, i ∈ R ∧ #R ≤ r + 1 ∧ ∀ c ∈ C, (∀ j ∈ R, j ≠ i → c j = 0) → c i = 0

/-- Adding a repair group `R` of `i`: the coordinate `i` comes for free. -/
theorem rho_union_repair [DecidableEq ι] (C : LinearCode K ι) {i : ι} {R : Finset ι}
    (hR : ∀ c ∈ C, (∀ j ∈ R, j ≠ i → c j = 0) → c i = 0) (hiR : i ∈ R) (S : Finset ι) :
    rho C (S ∪ R) = rho C (S ∪ R.erase i) := by
  have : W C (S ∪ R) = W C (S ∪ R.erase i) := by
    refine le_antisymm (inf_le_inf_left C (van_anti (union_subset_union_right
      (erase_subset i R)))) ?_
    rintro c ⟨hcC, hc⟩
    refine ⟨hcC, fun j hj => ?_⟩
    by_cases hji : j = i
    · subst hji
      exact hR c hcC fun l hl hli => hc l (mem_union_right _ (mem_erase.2 ⟨hli, hl⟩))
    · rcases mem_union.1 hj with hjS | hjR
      · exact hc j (mem_union_left _ hjS)
      · exact hc j (mem_union_right _ (mem_erase.2 ⟨hji, hjR⟩))
  rw [rho, rho, this]

/-- The growth phase: `j` repair-group steps give a set with `ρ ≤ j r` and gain `≥ j`. -/
theorem exists_gain [Finite ι] {C : LinearCode K ι} {r : ℕ} (hC : HasLocality C r) :
    ∀ j : ℕ, j * r < finrank K C → ∃ S : Finset ι, rho C S ≤ j * r ∧ rho C S + j ≤ #S
  | 0, _ => ⟨∅, by
      have : W C ∅ = C := by
        rw [W, inf_eq_left]
        intro x _ i hi
        exact absurd hi (notMem_empty i)
      have h0 : rho C ∅ = 0 := by rw [rho, this, Nat.sub_self]
      simp [h0]⟩
  | j + 1, hj => by
    classical
    obtain ⟨S, hS1, hS2⟩ := exists_gain hC j (lt_of_le_of_lt
      (Nat.mul_le_mul_right r (Nat.le_succ j)) hj)
    have hSk : rho C S < finrank K C := lt_of_le_of_lt hS1 (lt_of_le_of_lt
      (Nat.mul_le_mul_right r (Nat.le_succ j)) hj)
    obtain ⟨i, hiS, hlt⟩ := exists_rho_lt C hSk
    obtain ⟨R, hiR, hRcard, hR⟩ := hC i
    refine ⟨S ∪ R, ?_, ?_⟩
    · rw [rho_union_repair C hR hiR]
      have h1 := rho_union_le C S ((R.erase i) \ S)
      rw [union_sdiff_self_eq_union] at h1
      have h2 : #((R.erase i) \ S) ≤ r := by
        have := card_le_card (sdiff_subset (s := R.erase i) (t := S))
        rw [card_erase_of_mem hiR] at this
        omega
      rw [Nat.succ_mul]
      omega
    · rw [rho_union_repair C hR hiR]
      have h1 := rho_union_le C S ((R.erase i) \ S)
      rw [union_sdiff_self_eq_union] at h1
      have h3 : #(S ∪ R) = #S + #((R.erase i) \ S) + 1 := by
        have e1 : R \ S = insert i ((R.erase i) \ S) := by
          ext l
          simp only [mem_sdiff, mem_insert, mem_erase]
          constructor
          · rintro ⟨hl, hlS⟩
            by_cases hli : l = i
            · exact Or.inl hli
            · exact Or.inr ⟨⟨hli, hl⟩, hlS⟩
          · rintro (rfl | ⟨⟨-, hl⟩, hlS⟩)
            · exact ⟨hiR, hiS⟩
            · exact ⟨hl, hlS⟩
        have e2 : i ∉ (R.erase i) \ S := fun h => (mem_erase.1 (mem_sdiff.1 h).1).1 rfl
        have := card_union_of_disjoint (disjoint_sdiff : Disjoint S (R \ S))
        rw [union_sdiff_self_eq_union] at this
        rw [this, e1, card_insert_of_notMem e2]
        ring
      omega

/-- The completion phase: single coordinates raise `ρ` to `k - 1` without losing gain. -/
theorem exists_rho_eq [Finite ι] (C : LinearCode K ι) {g : ℕ} :
    ∀ m : ℕ, ∀ S : Finset ι, rho C S + m + 1 = finrank K C → rho C S + g ≤ #S →
      ∃ S' : Finset ι, rho C S' + 1 = finrank K C ∧ rho C S' + g ≤ #S'
  | 0, S, h1, h2 => ⟨S, by omega, h2⟩
  | m + 1, S, h1, h2 => by
    classical
    obtain ⟨i, hiS, hlt⟩ := exists_rho_lt C (S := S) (by omega)
    have hle : rho C (insert i S) ≤ rho C S + 1 := by
      have := rho_union_le C S {i}
      rwa [card_singleton, union_comm, ← insert_eq] at this
    have heq : rho C (insert i S) = rho C S + 1 := by omega
    refine exists_rho_eq C m (insert i S) (by omega) ?_
    rw [card_insert_of_notMem hiS]
    omega

/-- **The Gopalan–Huang–Simitci–Yekhanin bound.** A nonzero `[n, k]` code with locality `r ≥ 1`
whose nonzero words have weight at least `d` satisfies `d + k + ⌈k / r⌉ ≤ n + 2`. -/
theorem lrc_bound [Fintype ι] [DecidableEq K] {C : LinearCode K ι} {r : ℕ} (hr : 1 ≤ r)
    (hC : HasLocality C r) (hk : 1 ≤ finrank K C) {d : ℕ}
    (hd : ∀ c ∈ C, c ≠ 0 → d ≤ hammingNorm c) :
    d + finrank K C + (finrank K C + r - 1) / r ≤ Fintype.card ι + 2 := by
  classical
  set k := finrank K C
  set t := (k + r - 1) / r - 1
  have ht1 : 1 ≤ (k + r - 1) / r := (Nat.le_div_iff_mul_le hr).2 (by omega)
  have htr : t * r < k := by
    have h1 := Nat.div_mul_le_self (k + r - 1) r
    have h2 : (t + 1) * r = (k + r - 1) / r * r := by
      congr 1
      omega
    rw [Nat.succ_mul] at h2
    omega
  obtain ⟨S, hS1, hS2⟩ := exists_gain hC t htr
  obtain ⟨S', hS'1, hS'2⟩ := exists_rho_eq C (k - 1 - rho C S) S (by omega) hS2
  have hW : W C S' ≠ ⊥ := fun h => by
    rw [rho, h, finrank_bot, Nat.sub_zero] at hS'1
    omega
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  have h1 := hd c hc.1 hc0
  have h2 := hammingNorm_le_card_sub (x := c) (S := S') fun i hi => hc.2 i hi
  have h3 := card_le_univ S'
  omega

end LinearCode
