/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.BECPolarization

/-!
# Polar codes achieve the capacity of the binary erasure channel

The polar transform `G n : 𝔽₂^{2ⁿ} → 𝔽₂^{2ⁿ}` is defined recursively by
`G (n+1) u = (G n (u_even + u_odd), G n u_odd)` (`PolarBEC.G`).  A polar code with information
set `A` is `{G n u : u i = 0 for i ∉ A}`; it has `2^{|A|}` codewords (`G_injective`).

The input bit `i` is *recoverable* from an erasure pattern `e` (`PolarBEC.Rec`) if it is
determined by the unerased outputs together with the earlier bits `u_k`, `k < i`: this is what
the successive cancellation decoder needs.  Recoverability satisfies the polar recursion
(`rec_lo`, `rec_hi`):

* bit `2j` of the big code is recoverable iff bit `j` is recoverable in **both** halves,
* bit `2j+1` is recoverable iff bit `j` is recoverable in **at least one** half.

Since the halves see independent erasures, the failure probability of bit `i` is exactly
`PolarBEC.zf ε n i` (`zP_eq`).  If every information bit is recoverable then the codeword is
determined by the unerased outputs (`decodable`), so the decoding failure probability is at most
`∑_{i ∈ A} zf ε n i` (`errProb_le`).

**Theorem** (`PolarBEC.polar_capacity`; Arıkan 2009).  For every `R < 1 - ε` and `η > 0`, for
all large `n` there is a polar code of length `2ⁿ` with at least `R 2ⁿ` information bits whose
decoding failure probability on `BEC(ε)` is at most `η`.

## References

* E. Arıkan, *Channel polarization: a method for constructing capacity-achieving codes for
  symmetric binary-input memoryless channels*, IEEE Trans. Inform. Theory 55 (2009).
-/

open Finset

namespace PolarBEC

/-- Output positions of the length-`2ⁿ` polar code. -/
def Out : ℕ → Type
  | 0 => Unit
  | n + 1 => Out n ⊕ Out n

instance instFintypeOut : ∀ n, Fintype (Out n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 => by haveI := instFintypeOut n; exact inferInstanceAs (Fintype (Out n ⊕ Out n))

instance instDecEqOut : ∀ n, DecidableEq (Out n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n + 1 => by haveI := instDecEqOut n; exact inferInstanceAs (DecidableEq (Out n ⊕ Out n))

/-- The first half of the outputs of the doubled code. -/
def L {n : ℕ} (o : Out n) : Out (n + 1) := Sum.inl o

/-- The second half of the outputs of the doubled code. -/
def R {n : ℕ} (o : Out n) : Out (n + 1) := Sum.inr o

/-- Glue two half-length erasure patterns. -/
def glue {n : ℕ} (a b : Out n → Bool) : Out (n + 1) → Bool := Sum.elim a b

/-- Input `2j` of the doubled code. -/
def lo {n : ℕ} (j : Fin (2 ^ n)) : Fin (2 ^ (n + 1)) :=
  ⟨2 * j, by have := j.2; rw [pow_succ]; omega⟩

/-- Input `2j + 1` of the doubled code. -/
def hi {n : ℕ} (j : Fin (2 ^ n)) : Fin (2 ^ (n + 1)) :=
  ⟨2 * j + 1, by have := j.2; rw [pow_succ]; omega⟩

/-- Input `⌊i/2⌋` of the halved code. -/
def half {n : ℕ} (i : Fin (2 ^ (n + 1))) : Fin (2 ^ n) :=
  ⟨i / 2, by have := i.2; have : 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n; omega⟩

theorem lo_or_hi {n : ℕ} (i : Fin (2 ^ (n + 1))) : i = lo (half i) ∨ i = hi (half i) := by
  rcases Nat.even_or_odd' i.1 with ⟨j, hj | hj⟩
  · left; ext; simp only [lo, half]; omega
  · right; ext; simp only [hi, half]; omega

theorem lt_lo {n : ℕ} {k : Fin (2 ^ (n + 1))} {j : Fin (2 ^ n)} :
    k < lo j ↔ half k < j := by
  simp only [Fin.lt_def, lo, half]; omega

theorem lt_hi {n : ℕ} {k : Fin (2 ^ (n + 1))} {j : Fin (2 ^ n)} :
    k < hi j ↔ half k < j ∨ k = lo j := by
  simp only [Fin.lt_def, lo, hi, half, Fin.ext_iff]; omega

theorem half_lo {n : ℕ} (j : Fin (2 ^ n)) : half (lo j) = j := by
  ext; simp only [lo, half]; omega

theorem half_hi {n : ℕ} (j : Fin (2 ^ n)) : half (hi j) = j := by
  ext; simp only [hi, half]; omega

theorem lo_lt_hi {n : ℕ} (j : Fin (2 ^ n)) : lo j < hi j := by
  simp only [Fin.lt_def, lo, hi]; omega

theorem lo_ne_hi {n : ℕ} (j j' : Fin (2 ^ n)) : lo j ≠ hi j' := by
  simp only [ne_eq, Fin.ext_iff, lo, hi]; omega

/-- **The polar transform** (Arıkan's `F^{⊗n}` up to the bit-reversal permutation). -/
def G : (n : ℕ) → (Fin (2 ^ n) → ZMod 2) → Out n → ZMod 2
  | 0, u, _ => u ⟨0, by simp⟩
  | n + 1, u, Sum.inl o => G n (fun j => u (lo j) + u (hi j)) o
  | n + 1, u, Sum.inr o => G n (fun j => u (hi j)) o

theorem G_L {n : ℕ} (u : Fin (2 ^ (n + 1)) → ZMod 2) (o : Out n) :
    G (n + 1) u (L o) = G n (fun j => u (lo j) + u (hi j)) o := rfl

theorem G_R {n : ℕ} (u : Fin (2 ^ (n + 1)) → ZMod 2) (o : Out n) :
    G (n + 1) u (R o) = G n (fun j => u (hi j)) o := rfl

theorem G_sub : ∀ (n : ℕ) (u v : Fin (2 ^ n) → ZMod 2) (o : Out n),
    G n (u - v) o = G n u o - G n v o
  | 0, _, _, _ => rfl
  | n + 1, u, v, Sum.inl o => by
    have : (fun j => (u - v) (lo j) + (u - v) (hi j)) =
        (fun j => u (lo j) + u (hi j)) - (fun j => v (lo j) + v (hi j)) := by
      funext j; simp only [Pi.sub_apply]; ring
    simp only [G, this, G_sub n]
  | n + 1, u, v, Sum.inr o => by
    have : (fun j => (u - v) (hi j)) = (fun j => u (hi j)) - (fun j => v (hi j)) := rfl
    simp only [G, this, G_sub n]

theorem G_zero : ∀ (n : ℕ) (o : Out n), G n 0 o = 0
  | 0, _ => rfl
  | n + 1, Sum.inl o => by
    simp only [G, Pi.zero_apply, add_zero]
    exact G_zero n o
  | n + 1, Sum.inr o => G_zero n o

/-- Input bit `i` is recoverable from the outputs not erased by `e` (`e o = true` means erased)
and the earlier input bits. -/
def Rec (n : ℕ) (e : Out n → Bool) (i : Fin (2 ^ n)) : Prop :=
  ∀ v : Fin (2 ^ n) → ZMod 2, (∀ k, k < i → v k = 0) → (∀ o, e o = false → G n v o = 0) →
    v i = 0

theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by fin_cases x <;> rfl

theorem zmod2_eq_one {x : ZMod 2} (h : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl h
  · rfl

/-- Combine two half-length inputs: `comb s t (2j) = s j + t j`, `comb s t (2j+1) = t j`. -/
def comb {n : ℕ} (s t : Fin (2 ^ n) → ZMod 2) (i : Fin (2 ^ (n + 1))) : ZMod 2 :=
  if i.1 % 2 = 0 then s (half i) + t (half i) else t (half i)

theorem comb_lo {n : ℕ} (s t : Fin (2 ^ n) → ZMod 2) (j : Fin (2 ^ n)) :
    comb s t (lo j) = s j + t j := by
  simp only [comb, half_lo, show (lo j).1 % 2 = 0 by simp only [lo]; omega, ↓reduceIte]

theorem comb_hi {n : ℕ} (s t : Fin (2 ^ n) → ZMod 2) (j : Fin (2 ^ n)) :
    comb s t (hi j) = t j := by
  simp only [comb, half_hi, show ¬ ((hi j).1 % 2 = 0) by simp only [hi]; omega, ↓reduceIte]

theorem G_comb_inl {n : ℕ} (s t : Fin (2 ^ n) → ZMod 2) (o : Out n) :
    G (n + 1) (comb s t) (L o) = G n s o := by
  simp only [G_L, comb_lo, comb_hi, add_assoc, zmod2_add_self, add_zero]

theorem G_comb_inr {n : ℕ} (s t : Fin (2 ^ n) → ZMod 2) (o : Out n) :
    G (n + 1) (comb s t) (R o) = G n t o := by
  simp only [G_R, comb_hi]

theorem comb_prefix {n : ℕ} {s t : Fin (2 ^ n) → ZMod 2} {j : Fin (2 ^ n)}
    (hs : ∀ k, k < j → s k = 0) (ht : ∀ k, k < j → t k = 0) (k : Fin (2 ^ (n + 1)))
    (hk : half k < j) : comb s t k = 0 := by
  rcases lo_or_hi k with h | h <;> rw [h]
  · rw [comb_lo, hs _ hk, ht _ hk, add_zero]
  · rw [comb_hi, ht _ hk]

/-- **Polar recursion, minus channel.**  Bit `2j` is recoverable iff bit `j` is recoverable in
both halves. -/
theorem rec_lo {n : ℕ} (e : Out (n + 1) → Bool) (j : Fin (2 ^ n)) :
    Rec (n + 1) e (lo j) ↔
      Rec n (fun o => e (L o)) j ∧ Rec n (fun o => e (R o)) j := by
  constructor
  · intro h
    constructor
    · intro s hs hG
      have := h (comb s 0) (fun k hk => comb_prefix hs (fun _ _ => rfl) k (lt_lo.1 hk))
        (fun o ho => by
          rcases o with o | o
          · exact (G_comb_inl _ _ o).trans (hG o ho)
          · exact (G_comb_inr _ _ o).trans (G_zero n o))
      rwa [comb_lo, Pi.zero_apply, add_zero] at this
    · intro t ht hG
      have := h (comb 0 t) (fun k hk => comb_prefix (fun _ _ => rfl) ht k (lt_lo.1 hk))
        (fun o ho => by
          rcases o with o | o
          · exact (G_comb_inl _ _ o).trans (G_zero n o)
          · exact (G_comb_inr _ _ o).trans (hG o ho))
      rwa [comb_lo, Pi.zero_apply, zero_add] at this
  · rintro ⟨h₀, h₁⟩ v hv hG
    have hs := h₀ (fun j => v (lo j) + v (hi j))
      (fun k hk => by
        rw [hv _ (lt_lo.2 (by rwa [half_lo])), hv _ (lt_lo.2 (by rwa [half_hi])), add_zero])
      (fun o ho => hG (L o) ho)
    have ht := h₁ (fun j => v (hi j)) (fun k hk => hv _ (lt_lo.2 (by rwa [half_hi])))
      (fun o ho => hG (R o) ho)
    rw [ht, add_zero] at hs
    exact hs

/-- **Polar recursion, plus channel.**  Bit `2j+1` is recoverable iff bit `j` is recoverable in
at least one half. -/
theorem rec_hi {n : ℕ} (e : Out (n + 1) → Bool) (j : Fin (2 ^ n)) :
    Rec (n + 1) e (hi j) ↔
      Rec n (fun o => e (L o)) j ∨ Rec n (fun o => e (R o)) j := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨h₀, h₁⟩ := hc
    simp only [Rec, not_forall] at h₀ h₁
    obtain ⟨s, hs, hGs, hsj⟩ := h₀
    obtain ⟨t, ht, hGt, htj⟩ := h₁
    have := h (comb s t)
      (fun k hk => by
        rcases lt_hi.1 hk with hk | rfl
        · exact comb_prefix hs ht k hk
        · rw [comb_lo, zmod2_eq_one hsj, zmod2_eq_one htj]; rfl)
      (fun o ho => by
        rcases o with o | o
        · exact (G_comb_inl _ _ o).trans (hGs o ho)
        · exact (G_comb_inr _ _ o).trans (hGt o ho))
    rw [comb_hi] at this
    exact htj this
  · intro h v hv hG
    rcases h with h₀ | h₁
    · have hs := h₀ (fun j => v (lo j) + v (hi j))
        (fun k hk => by
          rw [hv _ (lt_hi.2 (Or.inl (by rwa [half_lo]))),
            hv _ (lt_hi.2 (Or.inl (by rwa [half_hi]))), add_zero])
        (fun o ho => hG (L o) ho)
      rwa [hv _ (lo_lt_hi j), zero_add] at hs
    · exact h₁ (fun j => v (hi j)) (fun k hk => hv _ (lt_hi.2 (Or.inl (by rwa [half_hi]))))
        (fun o ho => hG (R o) ho)

theorem rec_zero (e : Out 0 → Bool) (i : Fin (2 ^ 0)) : Rec 0 e i ↔ e () = false := by
  have hi : i = ⟨0, by simp⟩ := Fin.ext (by have := i.2; simp at this; omega)
  subst hi
  constructor
  · intro h
    by_contra he
    have := h (fun _ => 1) (fun k hk => absurd hk (by simp))
      (fun o ho => absurd ho (by rw [show o = () from rfl]; simpa using he))
    exact one_ne_zero this
  · intro he v _ hG
    exact hG () he

/-! ### The erasure channel -/

/-- Probability of the erasure pattern `e` when each output is erased independently with
probability `ε`. -/
noncomputable def Pe (ε : ℝ) : (n : ℕ) → (Out n → Bool) → ℝ
  | 0, e => if e () then ε else 1 - ε
  | n + 1, e => Pe ε n (fun o => e (L o)) * Pe ε n (fun o => e (R o))

theorem sum_split (n : ℕ) (F : (Out (n + 1) → Bool) → ℝ) :
    ∑ e, F e = ∑ a : Out n → Bool, ∑ b : Out n → Bool, F (glue a b) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    (Equiv.sumArrowEquivProdArrow (Out n) (Out n) Bool : (Out (n + 1) → Bool) ≃ _) _ _
    (fun e => congrArg F (Sum.elim_comp_inl_inr e).symm)

theorem sum_unit (F : (Out 0 → Bool) → ℝ) :
    ∑ e, F e = F (fun _ => true) + F (fun _ => false) := by
  refine (Fintype.sum_equiv (Equiv.funUnique Unit Bool : (Out 0 → Bool) ≃ Bool) F
    (fun b => F (fun _ => b))
    (fun e => congrArg F (funext fun u => congrArg e (Subsingleton.elim (α := Unit) u ())))).trans
    ?_
  exact Fintype.sum_bool _

theorem Pe_nonneg {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : ∀ n e, 0 ≤ Pe ε n e
  | 0, e => by simp only [Pe]; split_ifs <;> linarith
  | n + 1, _ => mul_nonneg (Pe_nonneg h0 h1 n _) (Pe_nonneg h0 h1 n _)

/-- Independence of the two halves. -/
theorem sum_Pe_mul (ε : ℝ) (n : ℕ) (F H : (Out n → Bool) → ℝ) :
    ∑ e : Out (n + 1) → Bool, Pe ε (n + 1) e * (F (fun o => e (L o)) *
      H (fun o => e (R o))) = (∑ a, Pe ε n a * F a) * (∑ b, Pe ε n b * H b) := by
  rw [sum_split, sum_mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  change Pe ε n a * Pe ε n b * (F a * H b) = _
  ring

theorem sum_Pe (ε : ℝ) : ∀ n, ∑ e, Pe ε n e = 1
  | 0 => by rw [sum_unit]; simp [Pe]
  | n + 1 => by
    have := sum_Pe_mul ε n (fun _ => 1) (fun _ => 1)
    simp only [mul_one] at this
    rw [this, sum_Pe ε n, one_mul]

open Classical in
/-- Indicator that input bit `i` is not recoverable from the erasure pattern `e`. -/
noncomputable def fail (n : ℕ) (e : Out n → Bool) (i : Fin (2 ^ n)) : ℝ :=
  if Rec n e i then 0 else 1

theorem fail_of_rec {n : ℕ} {e : Out n → Bool} {i : Fin (2 ^ n)} (h : Rec n e i) :
    fail n e i = 0 := by simp [fail, h]

theorem fail_of_not {n : ℕ} {e : Out n → Bool} {i : Fin (2 ^ n)} (h : ¬ Rec n e i) :
    fail n e i = 1 := by simp [fail, h]

theorem fail_nonneg {n : ℕ} (e : Out n → Bool) (i : Fin (2 ^ n)) : 0 ≤ fail n e i := by
  unfold fail; split_ifs <;> norm_num

theorem fail_lo {n : ℕ} (e : Out (n + 1) → Bool) (j : Fin (2 ^ n)) :
    fail (n + 1) e (lo j) =
      1 - (1 - fail n (fun o => e (L o)) j) * (1 - fail n (fun o => e (R o)) j) := by
  by_cases h0 : Rec n (fun o => e (L o)) j <;> by_cases h1 : Rec n (fun o => e (R o)) j
  · rw [fail_of_rec ((rec_lo e j).2 ⟨h0, h1⟩), fail_of_rec h0, fail_of_rec h1]; ring
  · rw [fail_of_not (fun h => h1 ((rec_lo e j).1 h).2), fail_of_rec h0, fail_of_not h1]; ring
  · rw [fail_of_not (fun h => h0 ((rec_lo e j).1 h).1), fail_of_not h0, fail_of_rec h1]; ring
  · rw [fail_of_not (fun h => h0 ((rec_lo e j).1 h).1), fail_of_not h0, fail_of_not h1]; ring

theorem fail_hi {n : ℕ} (e : Out (n + 1) → Bool) (j : Fin (2 ^ n)) :
    fail (n + 1) e (hi j) = fail n (fun o => e (L o)) j * fail n (fun o => e (R o)) j := by
  by_cases h0 : Rec n (fun o => e (L o)) j <;> by_cases h1 : Rec n (fun o => e (R o)) j
  · rw [fail_of_rec ((rec_hi e j).2 (Or.inl h0)), fail_of_rec h0, fail_of_rec h1]; ring
  · rw [fail_of_rec ((rec_hi e j).2 (Or.inl h0)), fail_of_rec h0, fail_of_not h1]; ring
  · rw [fail_of_rec ((rec_hi e j).2 (Or.inr h1)), fail_of_not h0, fail_of_rec h1]; ring
  · rw [fail_of_not (fun h => ((rec_hi e j).1 h).elim h0 h1), fail_of_not h0, fail_of_not h1]
    ring

/-- Probability that input bit `i` is not recoverable. -/
noncomputable def zP (ε : ℝ) (n : ℕ) (i : Fin (2 ^ n)) : ℝ :=
  ∑ e, Pe ε n e * fail n e i

/-- **The synthetic erasure probabilities.**  Bit `i` fails with probability `zf ε n i`. -/
theorem zP_eq (ε : ℝ) : ∀ (n : ℕ) (i : Fin (2 ^ n)), zP ε n i = zf ε n i
  | 0, i => by
    have h : ∀ e : Out 0 → Bool, fail 0 e i = if e () then 1 else 0 := by
      intro e
      by_cases he : e () = false
      · rw [fail_of_rec ((rec_zero e i).2 he)]; simp [he]
      · rw [fail_of_not (fun h => he ((rec_zero e i).1 h))]; simp_all
    simp only [zP, h]
    rw [sum_unit]
    simp [Pe, zf]
  | n + 1, i => by
    have hlo : ∀ j, zP ε (n + 1) (lo j) = 2 * zP ε n j - zP ε n j ^ 2 := by
      intro j
      have hz : ∑ a, Pe ε n a * (1 - fail n a j) = 1 - zP ε n j := by
        simp only [mul_sub, mul_one, sum_sub_distrib, sum_Pe, zP]
      have hpt : ∀ e : Out (n + 1) → Bool, Pe ε (n + 1) e * fail (n + 1) e (lo j) =
          Pe ε (n + 1) e - Pe ε (n + 1) e *
            ((1 - fail n (fun o => e (L o)) j) * (1 - fail n (fun o => e (R o)) j)) := fun e => by
        rw [fail_lo]; ring
      rw [zP, sum_congr rfl fun e _ => hpt e, sum_sub_distrib, sum_Pe,
        sum_Pe_mul ε n (fun a => 1 - fail n a j) (fun a => 1 - fail n a j), hz]
      ring
    have hhi : ∀ j, zP ε (n + 1) (hi j) = zP ε n j ^ 2 := by
      intro j
      simp only [zP, fail_hi]
      rw [sum_Pe_mul ε n (fun a => fail n a j) (fun a => fail n a j), sq]
    rcases lo_or_hi i with h | h <;> rw [h]
    · rw [hlo, zP_eq ε n]
      exact (zf_even ε n (half i)).symm
    · rw [hhi, zP_eq ε n]
      exact (zf_odd ε n (half i)).symm

/-! ### Successive cancellation decoding -/

/-- **Decodability.**  If every information bit is recoverable from the erasure pattern, two
codewords of the polar code that agree on the unerased outputs come from the same message. -/
theorem decodable {n : ℕ} (A : Finset (Fin (2 ^ n))) (e : Out n → Bool)
    (h : ∀ i ∈ A, Rec n e i) (u u' : Fin (2 ^ n) → ZMod 2) (hu : ∀ i ∉ A, u i = 0)
    (hu' : ∀ i ∉ A, u' i = 0) (hagree : ∀ o, e o = false → G n u o = G n u' o) : u = u' := by
  have key : ∀ k : ℕ, ∀ i : Fin (2 ^ n), i.1 < k → (u - u') i = 0 := by
    intro k
    induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
      · exact ih i hi
      by_cases hA : i ∈ A
      · refine h i hA (u - u') (fun k' hk' => ih k' (by rw [Fin.lt_def] at hk'; omega))
          (fun o ho => ?_)
        rw [G_sub, hagree o ho, sub_self]
      · simp only [Pi.sub_apply, hu i hA, hu' i hA, sub_self]
  funext i
  exact sub_eq_zero.1 (key (i.1 + 1) i (Nat.lt_succ_self _))

/-- With no erasures every bit is recoverable. -/
theorem rec_none : ∀ (n : ℕ) (i : Fin (2 ^ n)), Rec n (fun _ => false) i
  | 0, i => (rec_zero _ i).2 rfl
  | n + 1, i => by
    rcases lo_or_hi i with h | h <;> rw [h]
    · exact (rec_lo _ _).2 ⟨rec_none n _, rec_none n _⟩
    · exact (rec_hi _ _).2 (Or.inl (rec_none n _))

/-- The polar transform is injective, so a polar code with information set `A` has `2^{|A|}`
codewords. -/
theorem G_injective (n : ℕ) : Function.Injective (G n) := fun u u' h =>
  decodable univ (fun _ => false) (fun i _ => rec_none n i) u u' (by simp) (by simp)
    (fun o _ => congrFun h o)

open Classical in
/-- Decoding failure probability of the polar code with information set `A` on `BEC(ε)`: the
probability that some two distinct messages give codewords agreeing on all unerased outputs. -/
noncomputable def errProb (ε : ℝ) (n : ℕ) (A : Finset (Fin (2 ^ n))) : ℝ :=
  ∑ e, Pe ε n e * if ∃ u u' : Fin (2 ^ n) → ZMod 2, (∀ i ∉ A, u i = 0) ∧ (∀ i ∉ A, u' i = 0) ∧
    (∀ o, e o = false → G n u o = G n u' o) ∧ u ≠ u' then 1 else 0

/-- **Union bound over successive cancellation.** -/
theorem errProb_le {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (n : ℕ) (A : Finset (Fin (2 ^ n))) :
    errProb ε n A ≤ ∑ i ∈ A, zf ε n i := by
  classical
  simp only [← zP_eq, zP, errProb]
  rw [sum_comm]
  simp only [← mul_sum]
  refine sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (Pe_nonneg h0 h1 n e)
  split_ifs with hbad
  · obtain ⟨u, u', hu, hu', hag, hne⟩ := hbad
    have : ¬ ∀ i ∈ A, Rec n e i := fun h => hne (decodable A e h u u' hu hu' hag)
    push Not at this
    obtain ⟨i, hiA, hi⟩ := this
    calc (1 : ℝ) = fail n e i := (fail_of_not hi).symm
      _ ≤ ∑ i ∈ A, fail n e i := single_le_sum (fun i _ => fail_nonneg e i) hiA
  · exact sum_nonneg fun i _ => fail_nonneg e i

/-- **Polar codes achieve the capacity `1 - ε` of the binary erasure channel.** -/
theorem polar_capacity {ε R η : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hR : R < 1 - ε) (hη : 0 < η) :
    ∃ n₀, ∀ n ≥ n₀, ∃ A : Finset (Fin (2 ^ n)), R * 2 ^ n ≤ #A ∧ errProb ε n A ≤ η := by
  obtain ⟨n₀, hn₀⟩ := exists_good hε0 hε1 hR hη
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨A', hA'sub, hcard, hsum⟩ := hn₀ n hn
  have hmap : A' = (univ.filter fun i : Fin (2 ^ n) => i.1 ∈ A').map Fin.valEmbedding := by
    ext k
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply]
    exact ⟨fun hk => ⟨⟨k, mem_range.1 (hA'sub hk)⟩, hk, rfl⟩, fun ⟨i, hi, hik⟩ => hik ▸ hi⟩
  refine ⟨univ.filter fun i : Fin (2 ^ n) => i.1 ∈ A', ?_, ?_⟩
  · rw [hmap, card_map] at hcard
    exact hcard
  · refine (errProb_le hε0 hε1 n _).trans ?_
    rw [hmap, sum_map] at hsum
    exact hsum

end PolarBEC
