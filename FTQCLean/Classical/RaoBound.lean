/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.BinaryMacWilliams

/-!
# The Rao bound for orthogonal arrays

A set `A ⊆ 𝔽₂ⁿ` is **balanced of strength `t`** (a binary orthogonal array of strength `t`, in its
Fourier form) if `∑_{a ∈ A} (-1)^{a · v} = 0` for every nonzero `v` of weight at most `t`
(`RaoBound.IsBalanced`): on any `t` coordinates every pattern appears equally often.

**Theorem** (`RaoBound.card_ball_le`, Rao 1947). A nonempty balanced set of strength `t` has at
least as many points as a Hamming ball of radius `⌊t/2⌋`:
`|A| ≥ ∑_{i ≤ t/2} C(n, i)`.

**Proof.** The characters `a ↦ (-1)^{a · v}` with `wt(v) ≤ t/2`, restricted to `A`, are pairwise
orthogonal: for `u ≠ v` the product is the character of `u + v`, a nonzero word of weight at most
`t`. Orthogonal nonzero vectors are linearly independent, and functions on `A` form a space of
dimension `|A|`.

**Linear codes** (`RaoBound.isBalanced_words`). A linear code whose dual has minimum distance
greater than `t` is balanced of strength `t`, so `|C| ≥ V(n, ⌊t/2⌋)` (`RaoBound.card_ball_le_words`)
— the sphere-packing bound for the dual code.

## References

* C. R. Rao, *Factorial experiments derivable from combinatorial arrangements of arrays*,
  J. Roy. Statist. Soc. Suppl. 9 (1947).
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 5, §5.
-/

open Finset LinearCode

namespace RaoBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `A` is balanced of strength `t`: the character sums of all nonzero words of weight at most `t`
vanish. -/
def IsBalanced (A : Finset (ι → ZMod 2)) (t : ℕ) : Prop :=
  ∀ v : ι → ZMod 2, v ≠ 0 → hammingNorm v ≤ t → ∑ a ∈ A, sgn (a ⬝ᵥ v) = 0

theorem sgn_mul_self (a : ZMod 2) : sgn a * sgn a = 1 := by
  rw [← sgn_add, show a + a = 0 by rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rfl, sgn_zero]

/-- **The Rao bound:** a nonempty balanced set of strength `t` has at least as many points as the
Hamming ball of radius `⌊t/2⌋`. -/
theorem card_ball_le {A : Finset (ι → ZMod 2)} {t : ℕ} (hA : IsBalanced A t) (hne : A.Nonempty) :
    #(univ.filter fun v : ι → ZMod 2 => hammingNorm v ≤ t / 2) ≤ #A := by
  set Ball := univ.filter fun v : ι → ZMod 2 => hammingNorm v ≤ t / 2
  let w : Ball → A → ℂ := fun v a => sgn (a.val ⬝ᵥ v.val)
  have horth : ∀ u v : Ball, ∑ a : A, w u a * w v a = if u = v then (#A : ℂ) else 0 := by
    intro u v
    simp only [w, ← sgn_add, ← dotProduct_add]
    rw [sum_coe_sort A (fun a => sgn (a ⬝ᵥ (u.val + v.val)))]
    split_ifs with huv
    · subst huv
      have : ∀ a ∈ A, sgn (a ⬝ᵥ (u.val + u.val)) = 1 := fun a _ => by
        rw [dotProduct_add, sgn_add, sgn_mul_self]
      rw [sum_congr rfl this, sum_const, nsmul_eq_mul, mul_one]
    · refine hA _ (fun h => huv (Subtype.ext ?_)) ?_
      · funext i
        have := congrFun h i
        simp only [Pi.add_apply, Pi.zero_apply] at this
        rcases F2.eq_zero_or_eq_one (u.val i) with h1 | h1 <;>
          rcases F2.eq_zero_or_eq_one (v.val i) with h2 | h2 <;> simp_all
      · have hu := (mem_filter.1 u.property).2
        have hv := (mem_filter.1 v.property).2
        calc hammingNorm (u.val + v.val) ≤ hammingNorm u.val + hammingNorm v.val :=
              hammingNorm_add_le _ _
          _ ≤ t := by omega
  have hli : LinearIndependent ℂ w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg u
    have h := congrArg (fun f : A → ℂ => ∑ a : A, f a * w u a) hg
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_mul,
      sum_const_zero, sum_mul] at h
    rw [sum_comm] at h
    simp only [mul_assoc, ← mul_sum, horth, mul_ite, mul_zero] at h
    rw [sum_ite_eq'] at h
    simp only [mem_univ, ite_true] at h
    have hA0 : (#A : ℂ) ≠ 0 := by exact_mod_cast (card_pos.2 hne).ne'
    exact (mul_eq_zero.1 h).resolve_right hA0
  have := hli.fintype_card_le_finrank
  rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_coe] at this

/-- **A linear code whose dual has minimum distance greater than `t` is balanced of strength
`t`.** -/
theorem isBalanced_words (C : LinearCode (ZMod 2) ι) {t : ℕ}
    (hd : ∀ v ∈ C.dual, v ≠ 0 → t < hammingNorm v) : IsBalanced (words C) t := by
  classical
  intro v hv0 hvt
  rw [sum_sgn_dotProduct]
  have : v ∉ C.dual := fun hv => absurd hvt (not_le.2 (hd v hv hv0))
  simp [this]

/-- **The Rao bound for linear codes:** if the dual has minimum distance greater than `t`, then
`|C| ≥ V(n, ⌊t/2⌋)`. -/
theorem card_ball_le_words (C : LinearCode (ZMod 2) ι) {t : ℕ}
    (hd : ∀ v ∈ C.dual, v ≠ 0 → t < hammingNorm v) :
    #(univ.filter fun v : ι → ZMod 2 => hammingNorm v ≤ t / 2) ≤ #(words C) :=
  card_ball_le (isBalanced_words C hd) ⟨0, mem_words.2 C.zero_mem⟩

end RaoBound
