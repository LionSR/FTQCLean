/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.InformationTheory.Coding.Kraft
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Elias gamma and delta codes

Universal prefix-free codes for the positive integers. Write `bin n` for the binary expansion
of `n` (most significant bit first, so it starts with `1` when `n ≥ 1`), of length
`⌊log₂ n⌋ + 1`.

* `EliasCodes.gamma n = 0^{⌊log₂ n⌋} ++ bin n`, of length `2⌊log₂ n⌋ + 1`
  (`EliasCodes.length_gamma`).
* `EliasCodes.delta n = gamma (⌊log₂ n⌋ + 1) ++ (bin n without its leading 1)`, of length
  `⌊log₂ n⌋ + 2⌊log₂(⌊log₂ n⌋ + 1)⌋ + 1` (`EliasCodes.length_delta`).
* `EliasCodes.gamma_injective`, `EliasCodes.delta_injective`: both are injective on the
  positive integers (decoding via `val (bin n) = n`).
* `EliasCodes.gamma_prefixFree`, `EliasCodes.delta_prefixFree`: both codes are prefix-free,
  hence uniquely decodable.
* `EliasCodes.kraft_gamma`: `∑_{n ∈ S} 2^{-(2⌊log₂ n⌋+1)} ≤ 1` for every finite set `S` of
  positive integers (Kraft's inequality for the gamma code).

## References

* P. Elias, *Universal codeword sets and representations of the integers*, IEEE Trans. Inform.
  Theory 21 (1975).
-/

namespace EliasCodes

open List InformationTheory

/-- The binary expansion, most significant bit first. -/
def bin : ℕ → List Bool
  | 0 => []
  | n + 1 => bin ((n + 1) / 2) ++ [decide ((n + 1) % 2 = 1)]
decreasing_by omega

/-- The value of a bit string (most significant bit first). -/
def val (l : List Bool) : ℕ := l.foldl (fun a b => 2 * a + if b then 1 else 0) 0

theorem val_append_singleton (l : List Bool) (b : Bool) :
    val (l ++ [b]) = 2 * val l + if b then 1 else 0 := by
  simp [val, foldl_append]

theorem bin_succ (n : ℕ) : bin (n + 1) = bin ((n + 1) / 2) ++ [decide ((n + 1) % 2 = 1)] := by
  rw [bin]

theorem val_bin (n : ℕ) : val (bin n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simp [bin, val]
    · rw [bin_succ, val_append_singleton, ih _ (by omega)]
      split_ifs with h <;> simp_all <;> omega

theorem bin_injective : Function.Injective bin := fun m n h => by
  rw [← val_bin m, ← val_bin n, h]

theorem length_bin {n : ℕ} (hn : 1 ≤ n) : (bin n).length = Nat.log 2 n + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [bin_succ, length_append, length_singleton]
    by_cases h2 : 2 ≤ n + 1
    · rw [ih _ (by omega) (by omega), Nat.log_of_one_lt_of_le (by norm_num) h2]
    · obtain rfl : n = 0 := by omega
      simp [bin]

theorem bin_head {n : ℕ} (hn : 1 ≤ n) : ∃ t, bin n = true :: t := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [bin_succ]
    by_cases h2 : 2 ≤ n + 1
    · obtain ⟨t, ht⟩ := ih ((n + 1) / 2) (by omega) (by omega)
      exact ⟨t ++ _, by rw [ht, cons_append]⟩
    · obtain rfl : n = 0 := by omega
      exact ⟨[], by simp [bin]⟩

/-- The Elias gamma code. -/
def gamma (n : ℕ) : List Bool := replicate (Nat.log 2 n) false ++ bin n

/-- The Elias delta code. -/
def delta (n : ℕ) : List Bool := gamma (Nat.log 2 n + 1) ++ (bin n).tail

theorem length_gamma {n : ℕ} (hn : 1 ≤ n) : (gamma n).length = 2 * Nat.log 2 n + 1 := by
  rw [gamma, length_append, length_replicate, length_bin hn]; ring

theorem length_delta {n : ℕ} (hn : 1 ≤ n) :
    (delta n).length = Nat.log 2 n + 2 * Nat.log 2 (Nat.log 2 n + 1) + 1 := by
  rw [delta, length_append, length_gamma (by omega), length_tail, length_bin hn]; omega

theorem gamma_injective : Function.Injective gamma := by
  intro m n h
  have hl := congrArg length h
  simp only [gamma, length_append, length_replicate] at hl
  apply bin_injective
  unfold gamma at h
  -- the two prefixes of zeros have equal length
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rfl
    · rw [length_bin hn] at hl; simp [bin] at hl
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [length_bin hm] at hl; simp [bin] at hl
    · rw [length_bin hm, length_bin hn] at hl
      have : Nat.log 2 m = Nat.log 2 n := by omega
      rw [this] at h
      exact append_cancel_left h

/-- Two words `0^a 1 t` and `0^b 1 t'` with one a prefix of the other have `a = b`. -/
theorem zeros_eq_of_prefix : ∀ {a b : ℕ} {t t' : List Bool},
    replicate a false ++ true :: t <+: replicate b false ++ true :: t' → a = b
  | 0, 0, _, _, _ => rfl
  | 0, b + 1, _, _, h => by simp [replicate_succ] at h
  | a + 1, 0, _, _, h => by simp [replicate_succ] at h
  | a + 1, b + 1, _, _, h => by
    simp only [replicate_succ, cons_append, cons_prefix_cons, true_and] at h
    rw [zeros_eq_of_prefix h]

theorem gamma_eq {n : ℕ} (hn : 1 ≤ n) :
    ∃ t, gamma n = replicate (Nat.log 2 n) false ++ true :: t := by
  obtain ⟨t, ht⟩ := bin_head hn
  exact ⟨t, by rw [gamma, ht]⟩

theorem gamma_eq_of_prefix {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (h : gamma m <+: gamma n) :
    gamma m = gamma n := by
  obtain ⟨t, ht⟩ := gamma_eq hm
  obtain ⟨t', ht'⟩ := gamma_eq hn
  have hab := zeros_eq_of_prefix (ht ▸ ht' ▸ h)
  refine h.eq_of_length ?_
  rw [length_gamma hm, length_gamma hn, hab]

/-- **The gamma code is prefix-free.** -/
theorem gamma_prefixFree : IsPrefixFree (gamma '' {n | 1 ≤ n}) := by
  rintro _ ⟨m, hm, rfl⟩ _ ⟨n, hn, rfl⟩ h
  exact gamma_eq_of_prefix hm hn h

theorem delta_injective {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (h : delta m = delta n) : m = n := by
  have hg : gamma (Nat.log 2 m + 1) = gamma (Nat.log 2 n + 1) := by
    have h1 : gamma (Nat.log 2 m + 1) <+: delta n := by rw [← h]; exact prefix_append _ _
    have h2 : gamma (Nat.log 2 n + 1) <+: delta n := prefix_append _ _
    rcases le_total (gamma (Nat.log 2 m + 1)).length (gamma (Nat.log 2 n + 1)).length with
      hle | hle
    · exact gamma_eq_of_prefix (by omega) (by omega) (prefix_of_prefix_length_le h1 h2 hle)
    · exact (gamma_eq_of_prefix (by omega) (by omega)
        (prefix_of_prefix_length_le h2 h1 hle)).symm
  have hlog : Nat.log 2 m = Nat.log 2 n := by
    have := gamma_injective hg; omega
  unfold delta at h
  rw [hg] at h
  have ht := append_cancel_left h
  obtain ⟨t, hbt⟩ := bin_head hm
  obtain ⟨t', hbt'⟩ := bin_head hn
  rw [hbt, hbt'] at ht
  simp only [tail_cons] at ht
  apply bin_injective
  rw [hbt, hbt', ht]

/-- **The delta code is prefix-free.** -/
theorem delta_prefixFree : IsPrefixFree (delta '' {n | 1 ≤ n}) := by
  rintro _ ⟨m, hm, rfl⟩ _ ⟨n, hn, rfl⟩ h
  have hg : gamma (Nat.log 2 m + 1) = gamma (Nat.log 2 n + 1) := by
    have h1 : gamma (Nat.log 2 m + 1) <+: delta n := (prefix_append _ _).trans h
    have h2 : gamma (Nat.log 2 n + 1) <+: delta n := prefix_append _ _
    rcases le_total (gamma (Nat.log 2 m + 1)).length (gamma (Nat.log 2 n + 1)).length with
      hle | hle
    · exact gamma_eq_of_prefix (by omega) (by omega) (prefix_of_prefix_length_le h1 h2 hle)
    · exact (gamma_eq_of_prefix (by omega) (by omega)
        (prefix_of_prefix_length_le h2 h1 hle)).symm
  have hlog : Nat.log 2 m = Nat.log 2 n := by
    have := gamma_injective hg; omega
  refine h.eq_of_length ?_
  rw [length_delta hm, length_delta hn, hlog]

/-- **Kraft's inequality for the gamma code.** -/
theorem kraft_gamma (S : Finset ℕ) (hS : ∀ n ∈ S, 1 ≤ n) :
    ∑ n ∈ S, (1 / 2 : ℝ) ^ (2 * Nat.log 2 n + 1) ≤ 1 := by
  classical
  have hpf : IsPrefixFree ((S.image gamma : Finset (List Bool)) : Set (List Bool)) := by
    refine gamma_prefixFree.anti ?_
    intro w hw
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hw
    exact ⟨n, hS n hn, rfl⟩
  have := hpf.finsetSum_one_div_card_pow_length_le_one
  rw [Finset.sum_image (fun a _ b _ h => gamma_injective h)] at this
  simp only [Fintype.card_bool, Nat.cast_ofNat] at this
  calc ∑ n ∈ S, (1 / 2 : ℝ) ^ (2 * Nat.log 2 n + 1)
      = ∑ n ∈ S, (1 / 2 : ℝ) ^ (gamma n).length :=
        Finset.sum_congr rfl fun n hn => by rw [length_gamma (hS n hn)]
    _ ≤ 1 := this

end EliasCodes
