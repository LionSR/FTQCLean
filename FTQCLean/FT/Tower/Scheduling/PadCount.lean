/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Scheduling.PadWaitsNoise
import FTQCLean.FT.Tower.Unencode.Bad

/-!
# Counting bad families of towers padded with wait locations

In Gottesman's model a wait is a location (`arXiv:1310.2984v3`, l.95), and every qubit is
exposed to the noise of a storage step at each time step at which no other location acts on it;
the error rate per physical qubit entering an error correction cycle includes the faults of
those steps (l.573–597). A tower with storage steps inserts wait locations after every level of
unencoding. A wait is absorbed into its owner, a location of the circuit before padding, along a
map `π` whose fibres have at most `k` points (`BadFamily.pull`,
`FT/Tower/Scheduling/PadWaitsNoise.lean`).

One level then multiplies the rate by `k` (the pullback), and applies the extended rectangles
of the level (`Gadgets.Unenc.exFam`). At the rate `p` the level costs the factor
`levelRatioW k p = k C(A, t + 1) (k p) ^ t`, `A = G.exRecBound`, in place of
`C(A, t + 1) p ^ t` without padding. For `t = 1` this is `C(A, 2) k² p`: the threshold of the
padded tower is the threshold without padding divided by `k²`.

## Main definitions

* `FTQCLean.Tower.Gadgets.levelRatioW`: the rate ratio of one padded level.

## Main statements

* `FTQCLean.Tower.Gadgets.levelRatioW_mul_le`: one level more squares the ratio, for `t ≥ 1` and
  a ratio at most `1`.
* `FTQCLean.Tower.Gadgets.Unenc.enumerator_pull_compDisj_exFam_le`,
  `FTQCLean.Tower.Gadgets.Unenc.enumerator_pull_union_copy_le`: the enumerators of the bad families
  of one padded level, for a logical location and for an output qubit.
* `FTQCLean.Tower.le_mul_pow_of_le_comp`, `FTQCLean.Tower.le_two_mul_of_le_comp_add`: the closed
  forms of the two recurrences, `E n p ≤ p a ^ (2 ^ n - 1)` and `R n p ≤ 2 c p`.
-/

open Finset

namespace BadFamily

variable {Ω Ω' : Type*} [Fintype Ω'] [DecidableEq Ω] [DecidableEq Ω']

/-- The members of a pullback along `π` lie in the preimage of a set containing every member of
the family. -/
theorem subset_of_mem_pull {F : BadFamily Ω} (π : Ω' → Ω) {T : Finset Ω}
    (hT : ∀ f ∈ F, f ⊆ T) : ∀ h ∈ F.pull π, h ⊆ univ.filter fun b => π b ∈ T := by
  refine subset_of_mem_compDisj fun f hf i hi g hg => ?_
  obtain ⟨b, hb, rfl⟩ := mem_image.1 hg
  rw [singleton_subset_iff, mem_filter]
  exact ⟨mem_univ _, (mem_filter.1 hb).2 ▸ hT f hf hi⟩

end BadFamily

namespace FTQCLean.Tower

/-! ### Closed forms of the recurrences -/

/-- **The doubly exponential decay from a one-level recurrence.** If `E 0 p ≤ p` and
`E (n + 1) p ≤ E n (p a(p))` for `p ≥ 0`, and the ratio `a` is nonnegative and satisfies
`a (p a(p)) ≤ a(p) ^ 2` whenever `a(p) ≤ 1`, then `E n p ≤ p a(p) ^ (2 ^ n - 1)` when
`a(p) ≤ 1` (the concatenated threshold argument, Gottesman `arXiv:1310.2984v3`, l.573–597, with
the storage steps of l.95 counted in `a`). -/
theorem le_mul_pow_of_le_comp {E : ℕ → ℝ → ℝ} {a : ℝ → ℝ} (ha0 : ∀ p, 0 ≤ p → 0 ≤ a p)
    (hsq : ∀ p, 0 ≤ p → a p ≤ 1 → a (p * a p) ≤ a p ^ 2) (h0 : ∀ p, 0 ≤ p → E 0 p ≤ p)
    (hstep : ∀ n p, 0 ≤ p → E (n + 1) p ≤ E n (p * a p)) :
    ∀ (n : ℕ) {p : ℝ}, 0 ≤ p → a p ≤ 1 → E n p ≤ p * a p ^ (2 ^ n - 1)
  | 0, p, hp, _ => by simpa using h0 p hp
  | n + 1, p, hp, hc => by
    have ha := ha0 p hp
    have hp' : 0 ≤ p * a p := mul_nonneg hp ha
    have hc2 := hsq p hp hc
    have hexp : 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 := by
      have := Nat.one_le_two_pow (n := n)
      rw [pow_succ]
      omega
    calc E (n + 1) p ≤ E n (p * a p) := hstep n p hp
      _ ≤ p * a p * a (p * a p) ^ (2 ^ n - 1) :=
          le_mul_pow_of_le_comp ha0 hsq h0 hstep n hp' (hc2.trans (pow_le_one₀ ha hc))
      _ ≤ p * a p * (a p ^ 2) ^ (2 ^ n - 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ha0 _ hp') hc2 _) hp'
      _ = p * a p ^ (2 ^ (n + 1) - 1) := by rw [hexp, ← pow_mul]; ring

/-- **The geometric sum from a one-level recurrence with a source term.** If `R 0 p ≤ 0` and
`R (n + 1) p ≤ R n (p a(p)) + c p` for `p ≥ 0`, with `a` as in `le_mul_pow_of_le_comp` and
`c ≥ 0`, then `R n p ≤ c p ∑_{j < n} a(p) ^ j` when `a(p) ≤ 1`. -/
theorem le_mul_sum_of_le_comp_add {R : ℕ → ℝ → ℝ} {a : ℝ → ℝ} {c : ℝ} (hc0 : 0 ≤ c)
    (ha0 : ∀ p, 0 ≤ p → 0 ≤ a p) (hsq : ∀ p, 0 ≤ p → a p ≤ 1 → a (p * a p) ≤ a p ^ 2)
    (h0 : ∀ p, 0 ≤ p → R 0 p ≤ 0) (hstep : ∀ n p, 0 ≤ p → R (n + 1) p ≤ R n (p * a p) + c * p) :
    ∀ (n : ℕ) {p : ℝ}, 0 ≤ p → a p ≤ 1 → R n p ≤ c * (p * ∑ j ∈ range n, a p ^ j)
  | 0, p, hp, _ => by simpa using h0 p hp
  | n + 1, p, hp, hc => by
    have ha := ha0 p hp
    have hp' : 0 ≤ p * a p := mul_nonneg hp ha
    have hle : a (p * a p) ≤ a p :=
      (hsq p hp hc).trans (by rw [sq]; exact mul_le_of_le_one_left ha hc)
    calc R (n + 1) p ≤ R n (p * a p) + c * p := hstep n p hp
      _ ≤ c * (p * a p * ∑ j ∈ range n, a (p * a p) ^ j) + c * p :=
          add_le_add_left (le_mul_sum_of_le_comp_add hc0 ha0 hsq h0 hstep n hp'
            (hle.trans hc)) _
      _ ≤ c * (p * a p * ∑ j ∈ range n, a p ^ j) + c * p := by
          refine add_le_add_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (sum_le_sum fun j _ => pow_le_pow_left₀ (ha0 _ hp') hle j) hp') hc0) _
      _ = c * (p * ∑ j ∈ range (n + 1), a p ^ j) := by
          have h : ∑ j ∈ range (n + 1), a p ^ j = (∑ j ∈ range n, a p ^ j) * a p + 1 := by
            rw [sum_range_succ', sum_mul]
            simp [pow_succ]
          rw [h]
          ring

/-- **The bound `2 c p`, uniform in the level**, from the recurrence of
`le_mul_sum_of_le_comp_add` when `a(p) ≤ 1/2` (Gottesman `arXiv:1310.2984v3`, l.573–597: the
error rate per physical qubit of the unencoded block is a constant times `p`). -/
theorem le_two_mul_of_le_comp_add {R : ℕ → ℝ → ℝ} {a : ℝ → ℝ} {c : ℝ} (hc0 : 0 ≤ c)
    (ha0 : ∀ p, 0 ≤ p → 0 ≤ a p) (hsq : ∀ p, 0 ≤ p → a p ≤ 1 → a (p * a p) ≤ a p ^ 2)
    (h0 : ∀ p, 0 ≤ p → R 0 p ≤ 0) (hstep : ∀ n p, 0 ≤ p → R (n + 1) p ≤ R n (p * a p) + c * p)
    (n : ℕ) {p : ℝ} (hp : 0 ≤ p) (hc : a p ≤ 1 / 2) : R n p ≤ 2 * c * p := by
  refine (le_mul_sum_of_le_comp_add hc0 ha0 hsq h0 hstep n hp (hc.trans (by norm_num))).trans ?_
  have hsum : ∑ j ∈ range n, a p ^ j ≤ 2 :=
    (sum_le_sum fun j _ => pow_le_pow_left₀ (ha0 p hp) hc j).trans (sum_geometric_two_le n)
  calc c * (p * ∑ j ∈ range n, a p ^ j) ≤ c * (p * 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hp) hc0
    _ = 2 * c * p := by ring

noncomputable section

namespace Gadgets

variable (G : Gadgets) (t : ℕ)

/-! ### The rate of one padded level -/

/-- **The rate ratio of one padded level**, `k C(A, t + 1) (k p) ^ t` with `A = G.exRecBound`:
the factor by which one level of unencoding followed by wait locations, each location absorbing
at most `k` of them, multiplies the rate `p` (Gottesman `arXiv:1310.2984v3`, l.95: a wait is a
location). -/
def levelRatioW (k : ℕ) (p : ℝ) : ℝ := k * G.levelRatio t (k * p)

theorem levelRatioW_nonneg (k : ℕ) {p : ℝ} (hp : 0 ≤ p) : 0 ≤ G.levelRatioW t k p :=
  mul_nonneg (Nat.cast_nonneg _) (G.levelRatio_nonneg t (mul_nonneg (Nat.cast_nonneg _) hp))

/-- One padded level more at the rate `p levelRatioW k p` multiplies the ratio by at most itself,
for `t ≥ 1` and a ratio at most `1`. -/
theorem levelRatioW_mul_le (ht : 1 ≤ t) (k : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hc : G.levelRatioW t k p ≤ 1) :
    G.levelRatioW t k (p * G.levelRatioW t k p) ≤ G.levelRatioW t k p ^ 2 := by
  have ha0 := G.levelRatioW_nonneg t k hp
  have h : G.levelRatioW t k (p * G.levelRatioW t k p) =
      G.levelRatioW t k p * G.levelRatioW t k p ^ t := by
    simp only [levelRatioW, levelRatio, mul_pow]
    ring
  rw [h, sq]
  exact mul_le_mul_of_nonneg_left (pow_le_of_le_one ha0 hc (by omega)) ha0

/-- For `t = 1` the padded ratio is the ratio without padding at the rate `k² p`. -/
theorem levelRatioW_one (k : ℕ) (p : ℝ) : G.levelRatioW 1 k p = G.levelRatio 1 (k ^ 2 * p) := by
  simp only [levelRatioW, levelRatio, pow_one]
  ring

/-! ### Enumerators of one padded level -/

namespace Unenc

variable {G} (U : G.Unenc) {Out O : Type} [Fintype O] [DecidableEq O]

/-- **One padded level for a logical location.** If every fibre of `π` has at most `k` points,
the pullback along `π` of the substitution of the extended rectangles of `U.step Y` into `F` has
enumerator at most that of `F` at the rate `p levelRatioW k p`. -/
theorem enumerator_pull_compDisj_exFam_le (Y : OutCirc Out O) (F : BadFamily Y.circ.Loc)
    {Ω' : Type*} [Fintype Ω'] [DecidableEq Ω'] (π : Ω' → (U.step Y).circ.Loc) {k : ℕ}
    (hk : ∀ l, #(univ.filter fun b => π b = l) ≤ k) {p : ℝ} (hp : 0 ≤ p) :
    ((F.compDisj (U.exFam t Y)).pull π).enumerator (fun _ => p) ≤
      F.enumerator fun _ => p * G.levelRatioW t k p := by
  have hkp : 0 ≤ (k : ℝ) * p := mul_nonneg (Nat.cast_nonneg _) hp
  refine (BadFamily.enumerator_pull_le _ π hk hp).trans
    ((BadFamily.enumerator_compDisj_le _ _ fun _ => hkp).trans
      (F.enumerator_mono (fun _ => BadFamily.enumerator_nonneg _ fun _ => hkp) fun i => ?_))
  refine (U.enumerator_exFam_le t Y i hkp).trans (le_of_eq ?_)
  rw [levelRatioW]
  ring

/-- **One padded level for an output qubit.** If every fibre of `π` has at most `k` points, the
pullback along `π` of the substitution of the extended rectangles of `U.step Y` into `F`, together
with the single locations of the copy of the decoding gadget of `o`, has enumerator at most that
of `F` at the rate `p levelRatioW k p` plus `|U| k p`. -/
theorem enumerator_pull_union_copy_le (Y : OutCirc Out O) (F : BadFamily Y.circ.Loc) (o : O)
    {Ω' : Type*} [Fintype Ω'] [DecidableEq Ω'] (π : Ω' → (U.step Y).circ.Loc) {k : ℕ}
    (hk : ∀ l, #(univ.filter fun b => π b = l) ≤ k) {p : ℝ} (hp : 0 ≤ p) :
    BadFamily.enumerator (BadFamily.pull (F.compDisj (U.exFam t Y) ∪
        univ.image fun y : U.frag.Loc =>
          ({Sum.inr (o, y)} : Finset ((G.compile Y.circ).Loc ⊕ O × U.frag.Loc))) π)
        (fun _ => p) ≤
      F.enumerator (fun _ => p * G.levelRatioW t k p) + Fintype.card U.frag.Loc * k * p := by
  have hkp : 0 ≤ (k : ℝ) * p := mul_nonneg (Nat.cast_nonneg _) hp
  refine (BadFamily.enumerator_pull_le _ π hk hp).trans
    ((BadFamily.enumerator_sum_le _ _ fun _ => hkp).trans (add_le_add ?_ ?_))
  · refine (BadFamily.enumerator_compDisj_le _ _ fun _ => hkp).trans
      (F.enumerator_mono (fun _ => BadFamily.enumerator_nonneg _ fun _ => hkp) fun i => ?_)
    refine (U.enumerator_exFam_le t Y i hkp).trans (le_of_eq ?_)
    rw [levelRatioW]
    ring
  · unfold BadFamily.enumerator
    refine (sum_image_le_of_nonneg fun h _ => prod_nonneg fun _ _ => hkp).trans (le_of_eq ?_)
    refine (sum_congr rfl fun u _ => prod_singleton (fun _ => (k : ℝ) * p) _).trans ?_
    rw [sum_const, card_univ, nsmul_eq_mul, mul_assoc]

end Unenc

end Gadgets

end

end FTQCLean.Tower
