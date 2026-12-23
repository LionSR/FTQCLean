/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Cyclic.Basic

/-!
# Burst errors

A *burst of length at most `b`* is an error pattern whose nonzero entries all lie in a window of
`b` consecutive positions (`Burst.IsBurst`). Channels with memory (fading, scratches, crosstalk)
produce such errors, and codes against them can be far more efficient than codes against the
same number of independent errors.

## Main results

* `Burst.finrank_add_le_of_detects`: a linear `[n, k]` code that detects every burst of length
  at most `b` has `k + b ≤ n`.
* `Burst.finrank_add_two_mul_le` (**Reiger bound**): a linear `[n, k]` code that corrects every
  burst of length at most `b` has `k + 2b ≤ n`.
* `Burst.detects_gen` : the cyclic code with generator polynomial `g ∣ X^n - 1` detects every
  *cyclic* burst of length at most `deg g = n - k`, so cyclic codes meet the detection bound.
* `Burst.correctsBursts_interleave` (**interleaving**): interleaving a code of minimum distance
  greater than `2t` to depth `λ` gives a code correcting every burst of length `λ t`.

## References

* S. H. Reiger, *Codes for the correction of "clustered" errors*, IRE Trans. Inform. Theory 6
  (1960).
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 10, §5.
* S. Lin and D. J. Costello, *Error Control Coding*, Ch. 9.
-/

open Finset Module Polynomial

namespace Burst

variable {K : Type*} [Field K] {n : ℕ}

/-- A burst of length at most `b`: the support lies in `[i, i + b)` for some `i`. -/
def IsBurst (b : ℕ) (e : Fin n → K) : Prop :=
  ∃ i : ℕ, ∀ j : Fin n, e j ≠ 0 → i ≤ j ∧ (j : ℕ) < i + b

/-- A code detects bursts of length at most `b` if no nonzero such burst is a codeword. -/
def DetectsBursts (C : LinearCode K (Fin n)) (b : ℕ) : Prop :=
  ∀ e ∈ C, IsBurst b e → e = 0

/-- A code corrects bursts of length at most `b` if distinct such bursts lie in distinct cosets. -/
def CorrectsBursts (C : LinearCode K (Fin n)) (b : ℕ) : Prop :=
  ∀ e₁ e₂, IsBurst b e₁ → IsBurst b e₂ → e₁ - e₂ ∈ C → e₁ = e₂

theorem isBurst_zero (b : ℕ) : IsBurst b (0 : Fin n → K) := ⟨0, fun _ h => absurd rfl h⟩

theorem DetectsBursts.mono {C : LinearCode K (Fin n)} {b b' : ℕ} (h : DetectsBursts C b)
    (hb : b' ≤ b) : DetectsBursts C b' := fun e he ⟨i, hi⟩ =>
  h e he ⟨i, fun j hj => ⟨(hi j hj).1, by have := (hi j hj).2; omega⟩⟩

/-- Correcting bursts of length `b` implies detecting them. -/
theorem CorrectsBursts.detectsBursts {C : LinearCode K (Fin n)} {b : ℕ} (h : CorrectsBursts C b) :
    DetectsBursts C b := fun e he hb =>
  h e 0 hb (isBurst_zero b) (by rwa [sub_zero])

/-! ### The dimension bounds -/

variable (K n) in
/-- Extension by zero of a word on the first `N` positions. -/
def extend (N : ℕ) : (Fin N → K) →ₗ[K] (Fin n → K) where
  toFun w j := if h : (j : ℕ) < N then w ⟨j, h⟩ else 0
  map_add' w w' := by
    funext j
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' a w := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

theorem extend_apply (N : ℕ) (w : Fin N → K) (j : Fin n) :
    extend K n N w j = if h : (j : ℕ) < N then w ⟨j, h⟩ else 0 := rfl

theorem extend_injective {N : ℕ} (hN : N ≤ n) : Function.Injective (extend K n N) := by
  intro w w' h
  funext j
  have := congrFun h ⟨j, by omega⟩
  simpa [extend_apply, j.isLt] using this

/-- If the range of `extend N` meets `C` trivially then `dim C + N ≤ n`. -/
theorem finrank_add_le_of_inf {C : LinearCode K (Fin n)} {N : ℕ} (hN : N ≤ n)
    (h : ∀ w, extend K n N w ∈ C → extend K n N w = 0) : finrank K C + N ≤ n := by
  set V := LinearMap.range (extend K n N)
  have hV : finrank K V = N := by
    rw [LinearMap.finrank_range_of_inj (extend_injective hN), Module.finrank_fin_fun]
  have hinf : C ⊓ V = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxC, w, rfl⟩
    exact (Submodule.mem_bot K).2 (h w hxC)
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq C V
  rw [hinf, finrank_bot, add_zero, hV] at h1
  have h2 := Submodule.finrank_le (C ⊔ V)
  rw [Module.finrank_fin_fun] at h2
  omega

/-- **Detection bound.** A linear `[n, k]` code detecting all bursts of length at most `b ≤ n`
has `k + b ≤ n`. -/
theorem finrank_add_le_of_detects {C : LinearCode K (Fin n)} {b : ℕ} (hb : b ≤ n)
    (h : DetectsBursts C b) : finrank K C + b ≤ n := by
  refine finrank_add_le_of_inf hb fun w hw => h _ hw ⟨0, fun j hj => ⟨Nat.zero_le _, ?_⟩⟩
  by_contra hjb
  simp [extend_apply, show ¬ (j : ℕ) < b by omega] at hj

/-- **Reiger bound.** A linear `[n, k]` code correcting all bursts of length at most `b`, with
`2b ≤ n`, has `k + 2b ≤ n`. -/
theorem finrank_add_two_mul_le {C : LinearCode K (Fin n)} {b : ℕ} (hb : 2 * b ≤ n)
    (h : CorrectsBursts C b) : finrank K C + 2 * b ≤ n := by
  refine finrank_add_le_of_inf hb fun w hw => ?_
  set x := extend K n (2 * b) w
  -- split `x` into its parts on `[0, b)` and `[b, 2b)`
  set e₁ : Fin n → K := fun j => if (j : ℕ) < b then x j else 0
  set e₂ : Fin n → K := fun j => if (j : ℕ) < b then 0 else -x j
  have hx : x = e₁ - e₂ := by
    funext j
    simp only [e₁, e₂, Pi.sub_apply]
    split_ifs <;> ring
  have hb₁ : IsBurst b e₁ := ⟨0, fun j hj => by
    simp only [e₁] at hj
    split_ifs at hj with h'
    · exact ⟨Nat.zero_le _, by omega⟩
    · exact absurd rfl hj⟩
  have hb₂ : IsBurst b e₂ := ⟨b, fun j hj => by
    simp only [e₂] at hj
    split_ifs at hj with h'
    · exact absurd rfl hj
    · refine ⟨by omega, ?_⟩
      by_contra h''
      simp [x, extend_apply, show ¬ (j : ℕ) < 2 * b by omega] at hj⟩
  have heq := h e₁ e₂ hb₁ hb₂ (hx ▸ hw)
  rw [hx, heq, sub_self]

/-! ### Cyclic codes detect cyclic bursts of length `n - k` -/

section Cyclic

open CyclicCode

/-- A cyclic burst of length at most `b`: the support lies in `{i, i + 1, …, i + b - 1}` modulo
`n`. -/
def IsCyclicBurst (b : ℕ) (c : ZMod n → K) : Prop :=
  ∃ i : ZMod n, ∀ j, c j ≠ 0 → (j - i).val < b

variable [NeZero n]

/-- The cyclic code generated by a divisor `g` of `X^n - 1` contains no nonzero cyclic burst of
length at most `deg g`: an `[n, k]` cyclic code detects all cyclic bursts of length `n - k`. -/
theorem detects_gen {g : K[X]} (hg : g ∣ X ^ n - 1) {c : ZMod n → K} (hc : c ∈ gen n g)
    {b : ℕ} (hb : b ≤ g.natDegree) (hburst : IsCyclicBurst b c) : c = 0 := by
  obtain ⟨i, hi⟩ := hburst
  -- rotate the burst to start at `0`
  set c' := shift^[n - i.val] c
  have hc' : c' ∈ gen n g := shift_iterate_mem (isCyclic_gen g) _ hc
  have hrot : ∀ j, c' j = c (j + i) := by
    intro j
    simp only [c', shift_iterate]
    congr 1
    have : ((n - i.val : ℕ) : ZMod n) = -i := by
      rw [Nat.cast_sub (ZMod.val_lt i).le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]
    rw [this, sub_neg_eq_add]
  have hsupp : ∀ j, c' j ≠ 0 → j.val < b := by
    intro j hj
    rw [hrot] at hj
    simpa using hi _ hj
  -- the rotated word is a polynomial of degree less than `b`
  have hcoeff : ∀ k, b ≤ k → (toPoly K c').coeff k = 0 := by
    intro k hk
    rw [coeff_toPoly]
    split_ifs with hkn
    · by_contra hne
      have := hsupp _ hne
      rw [ZMod.val_cast_of_lt hkn] at this
      omega
    · rfl
  have hdvd : g ∣ toPoly K c' := by
    rw [← fold_mem_gen_iff hg, fold_toPoly]
    exact hc'
  have hg0 : g ≠ 0 := by
    rintro rfl
    have := zero_dvd_iff.1 hg
    have h2 := congrArg natDegree this
    rw [natDegree_X_pow_sub_one, natDegree_zero] at h2
    exact NeZero.ne n h2
  have hp0 : toPoly K c' = 0 := by
    by_contra hp
    have h1 := natDegree_le_of_dvd hdvd hp
    have h2 : (toPoly K c').natDegree < b := by
      rcases Nat.eq_zero_or_pos b with hb0 | hb0
      · exact absurd (AddMonoidAlgebra.ext (Finsupp.ext fun k => by
          simpa using hcoeff k (by omega))) hp
      · rw [natDegree_lt_iff_degree_lt hp]
        exact (degree_lt_iff_coeff_zero _ _).2 fun k hk => hcoeff k (by exact_mod_cast hk)
    omega
  have hc'0 : c' = 0 := by rw [← fold_toPoly c', hp0, map_zero]
  funext j
  have := hrot (j - i)
  rw [sub_add_cancel, hc'0] at this
  exact this.symm

end Cyclic

/-! ### Interleaving -/

section Interleave

variable (n) in
/-- The interleaving of `C` to depth `l`: words of length `n l` written in `l` rows read column by
column (position `r + l j` holds entry `j` of row `r`), every row a codeword of `C`. -/
def interleave (C : LinearCode K (Fin n)) (l : ℕ) : LinearCode K (Fin (n * l)) where
  carrier := {w | ∀ r : Fin l, (fun j => w (finProdFinEquiv (j, r))) ∈ C}
  add_mem' hw hw' r := C.add_mem (hw r) (hw' r)
  zero_mem' _ := C.zero_mem
  smul_mem' a _ hw r := C.smul_mem a (hw r)

theorem mem_interleave {C : LinearCode K (Fin n)} {l : ℕ} {w : Fin (n * l) → K} :
    w ∈ interleave n C l ↔ ∀ r : Fin l, (fun j => w (finProdFinEquiv (j, r))) ∈ C := Iff.rfl

/-- A finite set of naturals in a half-open window of length `t·l`, all congruent mod `l` in the
sense of being `r + l j`, has at most `t` elements. -/
theorem card_row_le {l t i : ℕ} (r : ℕ) (s : Finset (Fin n))
    (hs : ∀ j ∈ s, i ≤ r + l * j ∧ r + l * j < i + l * t) : #s ≤ t := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  set a := s.min' hne
  have hsub : s.map Fin.valEmbedding ⊆ Finset.Ico (a : ℕ) (a + t) := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hx
    have haj : a ≤ j := s.min'_le j hj
    have h1 := hs a (s.min'_mem hne)
    have h2 := hs j hj
    have h3 : l * (j : ℕ) < l * (a + t) := by rw [mul_add]; omega
    have h4 := Nat.lt_of_mul_lt_mul_left h3
    simp only [Fin.valEmbedding_apply, Finset.mem_Ico]
    exact ⟨haj, h4⟩
  have := Finset.card_le_card hsub
  rwa [Finset.card_map, Nat.card_Ico, Nat.add_sub_cancel_left] at this

variable [DecidableEq K]

theorem hammingNorm_sub_le (a b : Fin n → K) :
    hammingNorm (a - b) ≤ hammingNorm a + hammingNorm b := by
  refine (Finset.card_le_card fun j hj => ?_).trans (Finset.card_union_le _ _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Pi.sub_apply] at hj ⊢
  by_contra h
  push Not at h
  rw [h.1, h.2, sub_zero] at hj
  exact hj rfl

/-- A row of a burst of length `l t` has at most `t` nonzero entries. -/
theorem hammingNorm_row_le {l t : ℕ} {e : Fin (n * l) → K} (he : IsBurst (l * t) e)
    (r : Fin l) : hammingNorm (fun j => e (finProdFinEquiv (j, r))) ≤ t := by
  obtain ⟨i, hi⟩ := he
  refine card_row_le (l := l) (i := i) r _ fun j hj => ?_
  have hj' : e (finProdFinEquiv (j, r)) ≠ 0 := (Finset.mem_filter.1 hj).2
  have := hi _ hj'
  simp only [finProdFinEquiv_apply_val] at this
  exact this

/-- **Interleaving.** If every nonzero codeword of `C` has weight greater than `2t`, its
interleaving to depth `l` corrects all bursts of length at most `l t`. -/
theorem correctsBursts_interleave {C : LinearCode K (Fin n)} {t : ℕ}
    (hC : ∀ c ∈ C, c ≠ 0 → 2 * t < hammingNorm c) (l : ℕ) :
    CorrectsBursts (interleave n C l) (l * t) := by
  intro e₁ e₂ h₁ h₂ hmem
  funext p
  obtain ⟨⟨j, r⟩, rfl⟩ := finProdFinEquiv.surjective p
  have hrow := mem_interleave.1 hmem r
  set d : Fin n → K := fun j => (e₁ - e₂) (finProdFinEquiv (j, r))
  have hd : d = 0 := by
    by_contra hne
    have hlt := hC d hrow hne
    have hle : hammingNorm d ≤ 2 * t := by
      have : d = (fun j => e₁ (finProdFinEquiv (j, r))) - fun j => e₂ (finProdFinEquiv (j, r)) :=
        rfl
      rw [this]
      calc _ ≤ hammingNorm (fun j => e₁ (finProdFinEquiv (j, r))) +
            hammingNorm (fun j => e₂ (finProdFinEquiv (j, r))) := hammingNorm_sub_le _ _
        _ ≤ t + t := Nat.add_le_add (hammingNorm_row_le h₁ r) (hammingNorm_row_le h₂ r)
        _ = 2 * t := by ring
    omega
  have := congrFun hd j
  simp only [d, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at this
  exact this

end Interleave

end Burst
