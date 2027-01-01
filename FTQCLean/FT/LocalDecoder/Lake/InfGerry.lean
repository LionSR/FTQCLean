/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.Lake.InfRuns
import FTQCLean.FT.LocalDecoder.Lake.Spread

/-!
# Lake's Gerrymandered pattern under the decoder with instantaneous messages

E. Lake, arXiv:2506.03266, proof of the proposition "Gerrymandering": the operator
`S(O) = O^{⊗(n-1)} ⊗ 1^{⊗|O|}`, iterated `l` times from `O = X`, is an error pattern (`pat n l`)
of extent `n^l` and weight `(n-1)^l` (`card_pat`). Lake states, for infinite message speed and
`n ≥ 5`, that the decoder fuses it level by level (his recursion for `a_l, b_l, c_l`) and takes time
`Θ(n^l)`; the computation for finite speed is omitted there.

## Main results

For the decoder `LakeInf.step` (instantaneous messages, on the line `ℤ`, no other errors) and
`n ≥ 5`:

* `iter_A`: at time `a_k` the pattern consists of the runs `[n^k spread m + a_k,
  n^k spread m + n^k - c_k)`, one per block of level `k`; in particular at time `a_l` it is the
  single run `[a_l, n^l - c_l)`.
* `two_mul_AC_le`: `2 (a_l + c_l + 1) ≤ n^l`, so that run has length more than `n^l / 2`.
* `anyons_ne_empty_of_lt`, `anyons_ne_empty_of_four_mul_lt`: the pattern is not decoded before
  time `a_l + (n^l - a_l - c_l)/2`, in particular before time `n^l / 4`.

## What is not proved here

The speed of Lake's local automaton is finite (`v ≥ 3`); here it is infinite, and the decoder is
then not local. The pattern is alone on the line; whether it stays slow inside independent
background noise (the robustness needed to turn this into a lower bound on the expected decoding
time under i.i.d. noise, see `docs/research/lake/lake_conjecture2.md`) is not addressed.
-/

open Finset

namespace LakeInf

/-! ### The parameters of the recursion -/

/-- The offsets `(a_k, c_k)` of Lake's recursion: `a_{k+1} = a_k + τ_k`,
`c_{k+1} = c_k + n^k + τ_k`, `τ_k = ⌈(a_k + c_k)/2⌉`. -/
def ac (n : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | k + 1 => ((ac n k).1 + ((ac n k).1 + (ac n k).2 + 1) / 2,
      (ac n k).2 + n ^ k + ((ac n k).1 + (ac n k).2 + 1) / 2)

/-- The left offset `a_k`, which is also the time at which phase `k` starts. -/
def A (n k : ℕ) : ℕ := (ac n k).1

/-- The right offset `c_k`. -/
def C (n k : ℕ) : ℕ := (ac n k).2

/-- The length `τ_k = ⌈(a_k + c_k)/2⌉` of phase `k`. -/
def tau (n k : ℕ) : ℕ := (A n k + C n k + 1) / 2

variable {n : ℕ}

theorem A_succ (k : ℕ) : A n (k + 1) = A n k + tau n k := rfl

theorem C_succ (k : ℕ) : C n (k + 1) = C n k + n ^ k + tau n k := rfl

theorem A_one : A n 1 = 0 := by simp [A, ac]

theorem C_one : C n 1 = 1 := by simp [C, ac]

/-- **The runs stay short**: `2 (a_k + c_k + 1) ≤ n^k` for `k ≥ 1` and `n ≥ 4`. -/
theorem two_mul_AC_le (hn : 4 ≤ n) : ∀ k, 1 ≤ k → 2 * (A n k + C n k + 1) ≤ n ^ k
  | 0, h => by omega
  | 1, _ => by rw [A_one, C_one, pow_one]; omega
  | k + 2, _ => by
    have ih := two_mul_AC_le hn (k + 1) (by omega)
    rw [A_succ, C_succ]
    have ht : 2 * tau n (k + 1) ≤ A n (k + 1) + C n (k + 1) + 1 := by unfold tau; omega
    have hp : n ^ (k + 2) = n * n ^ (k + 1) := by ring
    have : 4 * n ^ (k + 1) ≤ n * n ^ (k + 1) := Nat.mul_le_mul_right _ hn
    omega

theorem one_le_AC : ∀ k, 1 ≤ k → 1 ≤ A n k + C n k
  | 0, h => by omega
  | 1, _ => by rw [A_one, C_one]
  | k + 2, _ => by
    have := one_le_AC (k + 1) (by omega)
    rw [A_succ, C_succ]; omega

/-! ### The pattern -/

/-- Lake's Gerrymandered pattern `S^l(X)` as a set of error edges: `S(O)` is `n - 1` copies of
`O` followed by `|O| = n^l` error-free edges. -/
def pat (n : ℕ) : ℕ → Finset ℤ
  | 0 => {0}
  | l + 1 => (range (n - 1)).biUnion fun j => (pat n l).image (· + ((j * n ^ l : ℕ) : ℤ))

/-! ### Residues -/

theorem mod_succ_of_ne (hn : 3 ≤ n) {m : ℕ} (h : (m + 1) % (n - 1) ≠ 0) :
    (m + 1) % (n - 1) = m % (n - 1) + 1 := by
  have hmod : (m + 1) % (n - 1) = (m % (n - 1) + 1) % (n - 1) := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < n - 1 by omega)]
  have hlt := Nat.mod_lt m (show 0 < n - 1 by omega)
  rcases Nat.lt_or_ge (m % (n - 1) + 1) (n - 1) with h1 | h1
  · rw [hmod, Nat.mod_eq_of_lt h1]
  · have h2 : m % (n - 1) + 1 = n - 1 := by omega
    rw [h2, Nat.mod_self] at hmod
    exact absurd hmod h

theorem mod_of_succ_eq_zero (hn : 3 ≤ n) {m : ℕ} (h : (m + 1) % (n - 1) = 0) :
    m % (n - 1) = n - 2 := by
  have hmod : (m + 1) % (n - 1) = (m % (n - 1) + 1) % (n - 1) := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < n - 1 by omega)]
  have hlt := Nat.mod_lt m (show 0 < n - 1 by omega)
  rcases Nat.lt_or_ge (m % (n - 1) + 1) (n - 1) with h1 | h1
  · rw [hmod, Nat.mod_eq_of_lt h1] at h; omega
  · omega

theorem pow_sub_one_mod (hn : 3 ≤ n) {t : ℕ} (ht : 1 ≤ t) :
    ((n - 1) ^ t - 1) % (n - 1) = n - 2 := by
  have hpos : 1 ≤ (n - 1) ^ t := Nat.one_le_pow _ _ (by omega)
  apply mod_of_succ_eq_zero hn
  rw [Nat.sub_add_cancel hpos]
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  rw [pow_succ, Nat.mul_mod_left]

/-! ### The phases -/

/-- The left end of run `m` in phase `k`, after `s` steps of the phase. -/
def slo (n k s : ℕ) (m : ℕ) : ℤ :=
  (n : ℤ) ^ k * spread n m + A n k + (if m % (n - 1) = 0 then (s : ℤ) else -s)

/-- The right end of run `m` in phase `k`, after `s` steps of the phase. -/
def shi (n k s : ℕ) (m : ℕ) : ℤ :=
  (n : ℤ) ^ k * spread n m + (n : ℤ) ^ k - C n k + (if m % (n - 1) = n - 2 then -(s : ℤ) else s)

theorem runsSet_congr {N : ℕ} {lo hi lo' hi' : ℕ → ℤ}
    (h : ∀ m < N, lo m = lo' m ∧ hi m = hi' m) : runsSet N lo hi = runsSet N lo' hi' := by
  ext e
  rw [mem_runsSet, mem_runsSet]
  constructor
  · rintro ⟨m, hm, h1, h2⟩; exact ⟨m, hm, (h m hm).1 ▸ h1, (h m hm).2 ▸ h2⟩
  · rintro ⟨m, hm, h1, h2⟩; exact ⟨m, hm, (h m hm).1 ▸ h1, (h m hm).2 ▸ h2⟩

/-- The arithmetic facts used in a phase, cast to `ℤ`. -/
theorem phase_facts (hn : 5 ≤ n) {k s : ℕ} (hk : 1 ≤ k) (hs : s < tau n k) :
    2 * ((A n k : ℤ) + C n k + 1) ≤ (n : ℤ) ^ k ∧ 1 ≤ (A n k : ℤ) + C n k ∧
      2 * (s : ℤ) + 1 ≤ A n k + C n k := by
  have h1 := two_mul_AC_le (show 4 ≤ n by omega) k hk
  have h2 := one_le_AC (n := n) k hk
  have h3 : 2 * tau n k ≤ A n k + C n k + 1 := by unfold tau; omega
  refine ⟨by exact_mod_cast h1, by exact_mod_cast h2, ?_⟩
  have : 2 * s + 1 ≤ A n k + C n k := by omega
  exact_mod_cast this

/-- Two consecutive runs of one block are separated by the inner gap; runs of different blocks by
at least `n^k`. -/
theorem gap_phase (hn : 5 ≤ n) {k s m : ℕ} :
    ((m + 1) % (n - 1) ≠ 0 → slo n k s (m + 1) - shi n k s m = A n k + C n k - 2 * (s : ℤ)) ∧
    ((m + 1) % (n - 1) = 0 →
      (n : ℤ) ^ k + A n k + C n k + 2 * (s : ℤ) ≤ slo n k s (m + 1) - shi n k s m) := by
  have hP : (0 : ℤ) ≤ (n : ℤ) ^ k := by positivity
  constructor
  · intro hm
    have h1 := spread_succ (show 3 ≤ n by omega) hm
    have h2 := mod_succ_of_ne (show 3 ≤ n by omega) hm
    have h3 : m % (n - 1) ≠ n - 2 := by
      have := Nat.mod_lt (m + 1) (show 0 < n - 1 by omega); omega
    unfold slo shi
    rw [h1, ite_eq_right hm, ite_eq_right h3]
    push_cast
    ring
  · intro hm
    have h1 := spread_jump (show 4 ≤ n by omega) hm
    have h2 := mod_of_succ_eq_zero (show 3 ≤ n by omega) hm
    have h1' : ((spread n m : ℕ) : ℤ) + 2 ≤ (spread n (m + 1) : ℕ) := by exact_mod_cast h1
    have h4 : (n : ℤ) ^ k * spread n m + 2 * (n : ℤ) ^ k ≤ (n : ℤ) ^ k * spread n (m + 1) := by
      nlinarith
    unfold slo shi
    rw [ite_eq_left hm, ite_eq_left h2]
    linarith

theorem len_phase {k s : ℕ} (m : ℕ) :
    shi n k s m - slo n k s m = (n : ℤ) ^ k - A n k - C n k +
      ((if m % (n - 1) = n - 2 then -(s : ℤ) else s) -
        (if m % (n - 1) = 0 then (s : ℤ) else -s)) := by
  unfold slo shi; ring

theorem runs_phase (hn : 5 ≤ n) {k s : ℕ} (hk : 1 ≤ k) (hs : s < tau n k) (N : ℕ) :
    Runs N (slo n k s) (shi n k s) := by
  obtain ⟨hP, hAC, hs'⟩ := phase_facts hn hk hs
  constructor
  · intro m _
    have := len_phase (n := n) (k := k) (s := s) m
    split_ifs at this <;> linarith
  · intro m _
    by_cases hm : (m + 1) % (n - 1) = 0
    · have := (gap_phase hn (k := k) (s := s) (m := m)).2 hm
      have : (0 : ℤ) ≤ s := by positivity
      linarith
    · have := (gap_phase hn (k := k) (s := s) (m := m)).1 hm
      linarith

theorem dlo_phase (hn : 5 ≤ n) {k s : ℕ} (hk : 1 ≤ k) (hs : s < tau n k) (m : ℕ) :
    dlo (slo n k s) (shi n k s) m = if m % (n - 1) = 0 then 1 else -1 := by
  obtain ⟨hP, hAC, hs'⟩ := phase_facts hn hk hs
  have hs0 : (0 : ℤ) ≤ s := by positivity
  unfold dlo
  rcases m with _ | m
  · simp
  rw [ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel]
  have hlen := len_phase (n := n) (k := k) (s := s) (m + 1)
  have h02 : ¬ (0 = n - 2) := by omega
  by_cases hm : (m + 1) % (n - 1) = 0
  · have hg := (gap_phase hn (k := k) (s := s) (m := m)).2 hm
    rw [ite_eq_left hm, hm, ite_eq_right h02] at hlen
    rw [ite_eq_left hm, ite_eq_left (by linarith)]
  · have hg := (gap_phase hn (k := k) (s := s) (m := m)).1 hm
    rw [ite_eq_right hm] at hlen
    have hrun : (n : ℤ) ^ k - A n k - C n k ≤ shi n k s (m + 1) - slo n k s (m + 1) := by
      split_ifs at hlen <;> linarith
    rw [ite_eq_right hm, ite_eq_right (by linarith), ite_eq_left (by linarith)]

theorem dhi_phase (hn : 5 ≤ n) {k s l : ℕ} (hk : 1 ≤ k) (hkl : k < l) (hs : s < tau n k) (m : ℕ) :
    dhi ((n - 1) ^ (l - k)) (slo n k s) (shi n k s) m = if m % (n - 1) = n - 2 then -1 else 1 := by
  obtain ⟨hP, hAC, hs'⟩ := phase_facts hn hk hs
  have hs0 : (0 : ℤ) ≤ s := by positivity
  unfold dhi
  have hlen := len_phase (n := n) (k := k) (s := s) m
  have h02 : ¬ (n - 2 = 0) := by omega
  by_cases hN : m + 1 = (n - 1) ^ (l - k)
  · have hj : m % (n - 1) = n - 2 := by
      have := pow_sub_one_mod (show 3 ≤ n by omega) (t := l - k) (by omega)
      rwa [show (n - 1) ^ (l - k) - 1 = m by omega] at this
    rw [ite_eq_left hN, ite_eq_left hj]
  rw [ite_eq_right hN]
  by_cases hm1 : (m + 1) % (n - 1) = 0
  · have hj := mod_of_succ_eq_zero (show 3 ≤ n by omega) hm1
    have hg := (gap_phase hn (k := k) (s := s) (m := m)).2 hm1
    rw [ite_eq_left hj, hj, ite_eq_right h02] at hlen
    rw [ite_eq_left hj, ite_eq_right (by linarith), ite_eq_left (by linarith)]
  · have hj : m % (n - 1) ≠ n - 2 := by
      have := mod_succ_of_ne (show 3 ≤ n by omega) hm1
      have := Nat.mod_lt (m + 1) (show 0 < n - 1 by omega)
      omega
    have hg := (gap_phase hn (k := k) (s := s) (m := m)).1 hm1
    rw [ite_eq_right hj] at hlen
    have hrun : (n : ℤ) ^ k - A n k - C n k ≤ shi n k s m - slo n k s m := by
      split_ifs at hlen <;> linarith
    rw [ite_eq_right hj, ite_eq_left (by linarith)]

/-- **One step inside phase `k`**: the ends of the inner gaps move into the gaps, the outer ends of
each block move inwards. -/
theorem step_phase (hn : 5 ≤ n) {k s l : ℕ} (hk : 1 ≤ k) (hkl : k < l) (hs : s < tau n k) :
    step (runsSet ((n - 1) ^ (l - k)) (slo n k s) (shi n k s)) =
      runsSet ((n - 1) ^ (l - k)) (slo n k (s + 1)) (shi n k (s + 1)) := by
  rw [(runs_phase hn hk hs _).step_eq]
  apply runsSet_congr
  intro m _
  rw [dlo_phase hn hk hs, dhi_phase hn hk hkl hs]
  unfold slo shi
  constructor <;> split_ifs <;> push_cast <;> ring

/-- Overlapping intervals `[x j, y j)`, `j ≤ J`, cover `[x 0, y J)`. -/
theorem exists_cover (x y : ℕ → ℤ) {e : ℤ} :
    ∀ J, x 0 ≤ e → e < y J → (∀ j < J, x (j + 1) ≤ y j) → ∃ j ≤ J, x j ≤ e ∧ e < y j
  | 0, h0, hJ, _ => ⟨0, le_rfl, h0, hJ⟩
  | J + 1, h0, hJ, hov => by
    by_cases he : e < y J
    · obtain ⟨j, hj, h⟩ := exists_cover x y J h0 he fun j hj => hov j (by omega)
      exact ⟨j, by omega, h⟩
    · exact ⟨J + 1, le_rfl, (hov J (by omega)).trans (not_lt.1 he), hJ⟩

theorem mul_add_mod_self {q j d : ℕ} (hj : j < d) : (q * d + j) % d = j := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

theorem mul_add_div_self {q j d : ℕ} (hj : j < d) : (q * d + j) / d = q := by
  rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, add_zero]

/-- The ends of run `M (n-1) + j` at the end of phase `k`. -/
theorem ends_block (hn : 5 ≤ n) {k M j : ℕ} (hj : j < n - 1) :
    slo n k (tau n k) (M * (n - 1) + j) = (n : ℤ) ^ (k + 1) * spread n M + j * (n : ℤ) ^ k +
      A n k + (if j = 0 then (tau n k : ℤ) else -(tau n k : ℤ)) ∧
    shi n k (tau n k) (M * (n - 1) + j) = (n : ℤ) ^ (k + 1) * spread n M + j * (n : ℤ) ^ k +
      (n : ℤ) ^ k - C n k + (if j = n - 2 then -(tau n k : ℤ) else (tau n k : ℤ)) := by
  have hsp := spread_mul_add (show 3 ≤ n by omega) M hj
  have hmod := mul_add_mod_self (q := M) hj
  unfold slo shi
  rw [hsp, hmod]
  push_cast
  constructor <;> ring

/-- **End of phase `k`**: the `n - 1` runs of each block have merged into one run, the run of
phase `k + 1`. -/
theorem merge_phase (hn : 5 ≤ n) {k l : ℕ} (hk : 1 ≤ k) (hkl : k < l) :
    runsSet ((n - 1) ^ (l - k)) (slo n k (tau n k)) (shi n k (tau n k)) =
      runsSet ((n - 1) ^ (l - (k + 1))) (slo n (k + 1) 0) (shi n (k + 1) 0) := by
  have hP := two_mul_AC_le (show 4 ≤ n by omega) k hk
  have ht1 : 2 * tau n k ≤ A n k + C n k + 1 := by unfold tau; omega
  have ht2 : A n k + C n k ≤ 2 * tau n k := by unfold tau; omega
  have hP' : 2 * (tau n k : ℤ) ≤ (n : ℤ) ^ k := by
    have : 2 * tau n k ≤ n ^ k := by omega
    exact_mod_cast this
  have ht2' : (A n k : ℤ) + C n k ≤ 2 * tau n k := by exact_mod_cast ht2
  have hpow : (n : ℤ) ^ (k + 1) = n * (n : ℤ) ^ k := by ring
  have hN : (n - 1) ^ (l - k) = (n - 1) ^ (l - (k + 1)) * (n - 1) := by
    rw [← pow_succ]; congr 1; omega
  have hn' : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by push_cast [show 1 ≤ n by omega]; ring
  have hn2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by push_cast [show 2 ≤ n by omega]; ring
  have hPk : (0 : ℤ) ≤ (n : ℤ) ^ k := by positivity
  ext e
  rw [mem_runsSet, mem_runsSet]
  constructor
  · rintro ⟨m, hm, h1, h2⟩
    set M := m / (n - 1)
    set j := m % (n - 1)
    have hj : j < n - 1 := Nat.mod_lt m (by omega)
    have hmj : m = M * (n - 1) + j := (Nat.div_add_mod' m (n - 1)).symm
    have hM : M < (n - 1) ^ (l - (k + 1)) := by
      rw [hN] at hm
      exact (Nat.div_lt_iff_lt_mul (by omega)).2 hm
    refine ⟨M, hM, ?_, ?_⟩
    · rw [hmj, (ends_block hn hj).1] at h1
      unfold slo
      rw [A_succ]
      have hjz : (j : ℤ) * (n : ℤ) ^ k ≥ 0 := by positivity
      split_ifs at h1 with h0
      · push_cast; split_ifs <;> linarith
      · have : (1 : ℤ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
        have : (n : ℤ) ^ k ≤ j * (n : ℤ) ^ k := by nlinarith
        push_cast; split_ifs <;> linarith
    · rw [hmj, (ends_block hn hj).2] at h2
      unfold shi
      rw [C_succ]
      have hjle : (j : ℤ) ≤ n - 2 := by
        have : j ≤ n - 2 := by omega
        exact_mod_cast (show (j : ℤ) ≤ ((n - 2 : ℕ) : ℤ) by exact_mod_cast this).trans_eq hn2
      split_ifs at h2 with h0
      · subst j
        push_cast
        split_ifs <;> nlinarith
      · have hj3 : (j : ℤ) ≤ n - 3 := by
          have : j ≤ n - 3 := by omega
          have h3 : ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 := by push_cast [show 3 ≤ n by omega]; ring
          exact_mod_cast (show (j : ℤ) ≤ ((n - 3 : ℕ) : ℤ) by exact_mod_cast this).trans_eq h3
        push_cast
        split_ifs <;> nlinarith
  · rintro ⟨M, hM, h1, h2⟩
    have hlo0 := (ends_block hn (k := k) (M := M) (j := 0) (by omega)).1
    have hhiJ := (ends_block hn (k := k) (M := M) (j := n - 2) (by omega)).2
    have h1' : (n : ℤ) ^ (k + 1) * spread n M + A n k + tau n k ≤ e := by
      unfold slo at h1
      rw [A_succ] at h1
      push_cast at h1
      split_ifs at h1 <;> linarith
    have h2' : e < (n : ℤ) ^ (k + 1) * spread n M + ((n : ℤ) - 1) * (n : ℤ) ^ k - C n k -
        tau n k := by
      unfold shi at h2
      rw [C_succ] at h2
      push_cast at h2
      split_ifs at h2 <;> nlinarith
    obtain ⟨j, hj, hje⟩ := exists_cover (fun j => slo n k (tau n k) (M * (n - 1) + j))
      (fun j => shi n k (tau n k) (M * (n - 1) + j)) (e := e) (n - 2)
      (by
        rw [hlo0]
        simp only [Nat.cast_zero, zero_mul, add_zero, ite_eq_left]
        linarith)
      (by
        rw [hhiJ, ite_eq_left rfl, hn2]
        have : ((n : ℤ) - 2) * (n : ℤ) ^ k + (n : ℤ) ^ k = ((n : ℤ) - 1) * (n : ℤ) ^ k := by ring
        linarith)
      (by
        intro j hj
        rw [(ends_block hn (k := k) (M := M) (j := j + 1) (by omega)).1,
          (ends_block hn (k := k) (M := M) (j := j) (by omega)).2,
          ite_eq_right (show j + 1 ≠ 0 by omega), ite_eq_right (show j ≠ n - 2 by omega)]
        push_cast
        linarith)
    refine ⟨M * (n - 1) + j, ?_, hje⟩
    rw [hN]
    calc M * (n - 1) + j < M * (n - 1) + (n - 1) := by omega
      _ = (M + 1) * (n - 1) := by ring
      _ ≤ (n - 1) ^ (l - (k + 1)) * (n - 1) := Nat.mul_le_mul_right _ hM

/-- **Lake's pattern is the state at the start of phase 1**: the runs `[n spread m, n spread m +
n - 1)`, `m < (n-1)^l`. -/
theorem pat_eq (hn : 5 ≤ n) : ∀ l, pat n (l + 1) = runsSet ((n - 1) ^ l) (slo n 1 0) (shi n 1 0)
  | 0 => by
    ext e
    rw [mem_runsSet]
    simp only [pat, pow_zero, Nat.lt_one_iff, exists_eq_left, mem_biUnion, mem_range,
      mem_image, mem_singleton]
    unfold slo shi
    rw [A_one, C_one, spread_zero]
    simp only [Nat.zero_mod, ite_eq_left, mul_zero, zero_add, pow_one, add_zero,
      CharP.cast_eq_zero, neg_zero]
    have h02 : ¬ (0 = n - 2) := by omega
    rw [ite_eq_right h02]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have : (j : ℤ) < ((n - 1 : ℕ) : ℤ) := by exact_mod_cast hj
      push_cast [show 1 ≤ n by omega] at this
      push_cast
      constructor <;> linarith
    · rintro ⟨h1, h2⟩
      refine ⟨e.toNat, by omega, ?_⟩
      push_cast; omega
  | l + 1 => by
    have ih := pat_eq hn l
    ext e
    rw [pat, mem_runsSet]
    simp only [mem_biUnion, mem_range, mem_image]
    rw [ih]
    have hslo : ∀ m, slo n 1 0 m = (n : ℤ) * spread n m := by
      intro m; unfold slo; rw [A_one]; split_ifs <;> simp
    have hshi : ∀ m, shi n 1 0 m = (n : ℤ) * spread n m + n - 1 := by
      intro m; unfold shi; rw [C_one]; split_ifs <;> simp
    simp only [hslo, hshi, mem_runsSet]
    constructor
    · rintro ⟨j, hj, x, ⟨m, hm, h1, h2⟩, rfl⟩
      refine ⟨j * (n - 1) ^ l + m, ?_, ?_⟩
      · calc j * (n - 1) ^ l + m < j * (n - 1) ^ l + (n - 1) ^ l := by omega
          _ = (j + 1) * (n - 1) ^ l := by ring
          _ ≤ (n - 1) * (n - 1) ^ l := Nat.mul_le_mul_right _ hj
          _ = (n - 1) ^ (l + 1) := by ring
      · rw [spread_high (show 3 ≤ n by omega) hj l m hm]
        push_cast
        have hid : (n : ℤ) * (j * (n : ℤ) ^ l + spread n m) =
            j * (n : ℤ) ^ (l + 1) + n * spread n m := by ring
        constructor <;> linarith
    · rintro ⟨m', hm', h1, h2⟩
      have hpos : 0 < (n - 1) ^ l := pow_pos (by omega) _
      set j := m' / (n - 1) ^ l
      set m := m' % (n - 1) ^ l
      have hj : j < n - 1 := by
        rw [Nat.div_lt_iff_lt_mul hpos]
        calc m' < (n - 1) ^ (l + 1) := hm'
          _ = (n - 1) * (n - 1) ^ l := by ring
      have hm : m < (n - 1) ^ l := Nat.mod_lt _ hpos
      have hdec : m' = j * (n - 1) ^ l + m := by
        rw [Nat.mul_comm]; exact (Nat.div_add_mod m' _).symm
      rw [hdec, spread_high (show 3 ≤ n by omega) hj l m hm] at h1 h2
      push_cast at h1 h2
      refine ⟨j, hj, e - ((j * n ^ (l + 1) : ℕ) : ℤ), ⟨m, hm, ?_, ?_⟩, by ring⟩
      · have hid : (n : ℤ) * (j * (n : ℤ) ^ l + spread n m) =
            j * (n : ℤ) ^ (l + 1) + n * spread n m := by ring
        push_cast; linarith
      · have hid : (n : ℤ) * (j * (n : ℤ) ^ l + spread n m) =
            j * (n : ℤ) ^ (l + 1) + n * spread n m := by ring
        push_cast; linarith

/-! ### Iteration -/

theorem iter_phase (hn : 5 ≤ n) {k l : ℕ} (hk : 1 ≤ k) (hkl : k < l) :
    ∀ s, s ≤ tau n k → step^[s] (runsSet ((n - 1) ^ (l - k)) (slo n k 0) (shi n k 0)) =
      runsSet ((n - 1) ^ (l - k)) (slo n k s) (shi n k s)
  | 0, _ => rfl
  | s + 1, hs => by
    rw [Function.iterate_succ_apply', iter_phase hn hk hkl s (by omega),
      step_phase hn hk hkl (by omega)]

/-- **The state at the start of phase `k`** is reached at time `a_k`. -/
theorem iter_A (hn : 5 ≤ n) {l : ℕ} :
    ∀ k, 1 ≤ k → k ≤ l → step^[A n k] (pat n l) =
      runsSet ((n - 1) ^ (l - k)) (slo n k 0) (shi n k 0)
  | 0, h, _ => by omega
  | 1, _, hl => by
    obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
    rw [A_one, Function.iterate_zero_apply, pat_eq hn l', Nat.add_sub_cancel]
  | k + 2, _, hl => by
    rw [A_succ, add_comm, Function.iterate_add_apply, iter_A hn (k + 1) (by omega) (by omega),
      iter_phase hn (by omega) (by omega) _ le_rfl, merge_phase hn (by omega) (by omega)]

theorem Runs.anyons_ne_empty {N : ℕ} {lo hi : ℕ → ℤ} (h : Runs N lo hi) (hN : 0 < N) :
    anyons (runsSet N lo hi) ≠ ∅ :=
  Finset.ne_empty_of_mem (h.lo_mem hN)

/-- Before the last phase the pattern is not decoded. -/
theorem anyons_ne_empty_lt_A (hn : 5 ≤ n) {l : ℕ} :
    ∀ k, 1 ≤ k → k ≤ l → ∀ t < A n k, anyons (step^[t] (pat n l)) ≠ ∅
  | 0, h, _, _, _ => by omega
  | 1, _, _, t, ht => by rw [A_one] at ht; omega
  | k + 2, _, hl, t, ht => by
    by_cases htk : t < A n (k + 1)
    · exact anyons_ne_empty_lt_A hn (k + 1) (by omega) (by omega) t htk
    · rw [A_succ] at ht
      obtain ⟨s, rfl⟩ : ∃ s, t = s + A n (k + 1) := ⟨t - A n (k + 1), by omega⟩
      rw [Function.iterate_add_apply, iter_A hn (k + 1) (by omega) (by omega),
        iter_phase hn (by omega) (by omega) s (by omega)]
      exact (runs_phase hn (by omega) (by omega) _).anyons_ne_empty (pow_pos (by omega) _)

/-! ### The last run -/

theorem step_single {x y : ℤ} (hxy : x < y) :
    step (runsSet 1 (fun _ => x) (fun _ => y)) = runsSet 1 (fun _ => x + 1) (fun _ => y - 1) := by
  have h : Runs 1 (fun _ => x) (fun _ => y) := ⟨fun _ _ => hxy, fun m hm => by omega⟩
  rw [h.step_eq]
  apply runsSet_congr
  intro m hm
  obtain rfl : m = 0 := by omega
  simp [dlo, dhi, sub_eq_add_neg]

theorem iter_single {x y : ℤ} :
    ∀ u : ℕ, 2 * (u : ℤ) < y - x → step^[u] (runsSet 1 (fun _ => x) (fun _ => y)) =
      runsSet 1 (fun _ => x + u) (fun _ => y - u)
  | 0, _ => by simp
  | u + 1, hu => by
    rw [Function.iterate_succ_apply', iter_single u (by push_cast at hu; linarith),
      step_single (by push_cast at hu; linarith)]
    push_cast
    congr 1 <;> funext _ <;> ring

/-- **The time of the instantaneous decoder on Lake's pattern** (`n ≥ 5`, `l ≥ 1`): no step
`t < a_l + (n^l - a_l - c_l) / 2` removes all anyons. At time `a_l` the pattern is the single run
`[a_l, n^l - c_l)`. -/
theorem anyons_ne_empty_of_lt (hn : 5 ≤ n) {l : ℕ} (hl : 1 ≤ l) {t : ℕ}
    (ht : 2 * (t : ℤ) < 2 * A n l + ((n : ℤ) ^ l - A n l - C n l)) :
    anyons (step^[t] (pat n l)) ≠ ∅ := by
  by_cases htA : t < A n l
  · exact anyons_ne_empty_lt_A hn l hl le_rfl t htA
  obtain ⟨u, rfl⟩ : ∃ u, t = u + A n l := ⟨t - A n l, by omega⟩
  rw [Function.iterate_add_apply, iter_A hn l hl le_rfl, Nat.sub_self, pow_zero]
  have hrun : runsSet 1 (slo n l 0) (shi n l 0) =
      runsSet 1 (fun _ => (A n l : ℤ)) (fun _ => (n : ℤ) ^ l - C n l) := by
    apply runsSet_congr
    intro m hm
    obtain rfl : m = 0 := by omega
    unfold slo shi
    simp [spread_zero]
  push_cast at ht
  rw [hrun, iter_single u (by linarith)]
  exact Runs.anyons_ne_empty ⟨fun _ _ => by linarith, fun m hm => by omega⟩ one_pos

/-- **Lake's Gerrymandered pattern needs time at least `n^l / 4`** under the instantaneous
decoder (`n ≥ 5`, `l ≥ 1`), although it has only `(n-1)^l` errors. -/
theorem anyons_ne_empty_of_four_mul_lt (hn : 5 ≤ n) {l : ℕ} (hl : 1 ≤ l) {t : ℕ}
    (ht : 4 * t < n ^ l) : anyons (step^[t] (pat n l)) ≠ ∅ := by
  apply anyons_ne_empty_of_lt hn hl
  have h1 := two_mul_AC_le (show 4 ≤ n by omega) l hl
  have h1' : 2 * ((A n l : ℤ) + C n l + 1) ≤ (n : ℤ) ^ l := by exact_mod_cast h1
  have ht' : 4 * (t : ℤ) < (n : ℤ) ^ l := by exact_mod_cast ht
  have hA : (0 : ℤ) ≤ A n l := by positivity
  linarith

/-! ### The weight of the pattern -/

theorem pat_subset (hn : 2 ≤ n) : ∀ l, ∀ e ∈ pat n l, 0 ≤ e ∧ e < (n : ℤ) ^ l
  | 0, e, he => by rw [pat, mem_singleton] at he; subst he; simp
  | l + 1, e, he => by
    simp only [pat, mem_biUnion, mem_range, mem_image] at he
    obtain ⟨j, hj, x, hx, rfl⟩ := he
    obtain ⟨h1, h2⟩ := pat_subset hn l x hx
    have hj' : (j : ℤ) + 1 ≤ n := by
      have : j + 1 ≤ n := by omega
      exact_mod_cast this
    have hP : (0 : ℤ) ≤ (n : ℤ) ^ l := by positivity
    push_cast
    constructor
    · positivity
    · rw [pow_succ]; nlinarith

/-- **The weight of the pattern** is `(n-1)^l`. -/
theorem card_pat (hn : 2 ≤ n) : ∀ l, (pat n l).card = (n - 1) ^ l
  | 0 => by simp [pat]
  | l + 1 => by
    rw [pat, card_biUnion, sum_const_nat (m := (n - 1) ^ l), card_range, pow_succ, mul_comm]
    · intro j _
      rw [card_image_of_injective _ (add_left_injective _), card_pat hn l]
    · intro i _ j _ hij
      rw [Function.onFun, disjoint_left]
      intro e hei hej
      simp only [mem_image] at hei hej
      obtain ⟨x, hx, rfl⟩ := hei
      obtain ⟨y, hy, hxy⟩ := hej
      have hx' := pat_subset hn l x hx
      have hy' := pat_subset hn l y hy
      have hP : (0 : ℤ) < (n : ℤ) ^ l := by positivity
      push_cast at hxy
      rcases Nat.lt_or_gt_of_ne hij with h | h
      · have : (i : ℤ) + 1 ≤ j := by exact_mod_cast h
        nlinarith
      · have : (j : ℤ) + 1 ≤ i := by exact_mod_cast h
        nlinarith

end LakeInf
