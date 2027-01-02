/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Postselection.MemorylessPostselection
import FTQCLean.Binary.F2

/-!
# The repetition-code memory: syndromes, minimum-weight representatives, fault distance

Combinatorics of the `d`-qubit repetition code (`d = N + 1`, data `Fin (N + 1) → ZMod 2`, the
`N` checks `Z_j Z_{j+1}`), used by `FTQCLean.FT.Postselection.Repetition.Round` to apply
`MemorylessPostselection.memoryless_bound` to a postselected repetition-code memory.

* `RepetitionMemory.rep s`: a minimum-weight string with syndrome `s`; `RepetitionMemory.jw s`
  its weight (the junk weight of `s`).
* `RepetitionMemory.gam s b = rep s + b·1`: every bit string is `gam s b` for exactly one pair
  (`gam_bij`).
* `RepetitionMemory.add_eq_gam` (**the fault-distance property**, (FD1)–(FD2) of
  `docs/research/postselection/memoryless_postselection.md` for bit flips): flipping a string `e`
  maps `gam s b` to `gam (s + syn e) (b + c)`. The logical bit is unchanged, `c = 0`, whenever
  `jw s + wt e + jw (s + syn e) < N + 1`, and the junk weights differ by at most `wt e`.
-/

open Finset

namespace RepetitionMemory

variable {N : ℕ}

theorem zz : ∀ z : ZMod 2, z + z = 0 := by decide

/-- The syndrome of a bit string: the parities `x j + x (j + 1)`. -/
def syn (x : Fin (N + 1) → ZMod 2) : Fin N → ZMod 2 := fun j => x j.castSucc + x j.succ

theorem syn_add (x y : Fin (N + 1) → ZMod 2) : syn (x + y) = syn x + syn y := by
  funext j; simp only [syn, Pi.add_apply]; ring

/-- The all-ones string, the logical `X`. -/
def ones : Fin (N + 1) → ZMod 2 := fun _ => 1

theorem syn_ones : syn (ones (N := N)) = 0 := by
  funext j; simp only [syn, ones, Pi.zero_apply]; decide

/-- The preimage of a syndrome with first bit `0`: prefix sums. -/
def pre (s : Fin N → ZMod 2) : Fin (N + 1) → ZMod 2 :=
  fun i => ∑ j ∈ univ.filter (fun j : Fin N => j.val < i.val), s j

theorem pre_succ (s : Fin N → ZMod 2) (j : Fin N) : pre s j.succ = pre s j.castSucc + s j := by
  simp only [pre, Fin.val_succ, Fin.val_castSucc]
  rw [show univ.filter (fun j' : Fin N => j'.val < j.val + 1) =
      insert j (univ.filter (fun j' : Fin N => j'.val < j.val)) by
    ext j'; simp only [mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · intro h; rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
      · exact Or.inr h
      · exact Or.inl (Fin.ext h)
    · rintro (rfl | h) <;> omega]
  rw [sum_insert (by simp), add_comm]

theorem syn_pre (s : Fin N → ZMod 2) : syn (pre s) = s := by
  funext j; simp only [syn]; rw [pre_succ, ← add_assoc, ZModModule.add_self, zero_add]

theorem pre_zero (s : Fin N → ZMod 2) : pre s 0 = 0 := by simp [pre]

/-- The two preimages of a syndrome. -/
theorem eq_pre_or {x : Fin (N + 1) → ZMod 2} {s : Fin N → ZMod 2} (hx : syn x = s) :
    x = pre s + x 0 • ones := by
  funext i
  induction i using Fin.induction with
  | zero => simp [pre_zero, ones]
  | succ j ih =>
    have h1 : x j.succ = x j.castSucc + s j := by
      rw [← hx]; simp only [syn]; rw [← add_assoc, ZModModule.add_self, zero_add]
    rw [h1, ih]; simp only [Pi.add_apply, Pi.smul_apply, pre_succ, ones, smul_eq_mul]; ring

/-- The Hamming weight. -/
def wt (x : Fin (N + 1) → ZMod 2) : ℕ := (univ.filter fun i => x i ≠ 0).card

/-- `wt` is the Hamming weight `hammingNorm`. -/
theorem wt_eq_hammingNorm (x : Fin (N + 1) → ZMod 2) : wt x = hammingNorm x := rfl

theorem wt_add_le (x y : Fin (N + 1) → ZMod 2) : wt (x + y) ≤ wt x + wt y := by
  refine (card_le_card fun i hi => ?_).trans (card_union_le _ _)
  simp only [mem_filter, mem_univ, true_and, Pi.add_apply, mem_union] at hi ⊢
  by_contra h; simp only [not_or, ne_eq, not_not] at h
  rw [h.1, h.2, add_zero] at hi; exact hi rfl

theorem wt_add_ones (x : Fin (N + 1) → ZMod 2) : wt (x + ones) + wt x = N + 1 := by
  have hc := card_filter_add_card_filter_not (s := univ) (fun i => x i = 0)
  rw [card_univ, Fintype.card_fin] at hc
  have e1 : wt (x + ones) = (univ.filter fun i => x i = 0).card := by
    unfold wt; congr 1; refine filter_congr fun i _ => ?_
    simp only [Pi.add_apply, ones]; rcases F2.eq_zero_or_eq_one (x i) with h | h <;> rw [h] <;>
      decide
  have e2 : wt x = (univ.filter fun i => ¬ x i = 0).card := rfl
  omega

theorem wt_ones : wt (ones (N := N)) = N + 1 := by
  have := wt_add_ones (0 : Fin (N + 1) → ZMod 2); simpa [wt] using this

/-- **A minimum-weight representative** of a syndrome. -/
def rep (s : Fin N → ZMod 2) : Fin (N + 1) → ZMod 2 :=
  if wt (pre s) ≤ wt (pre s + ones) then pre s else pre s + ones

/-- **The junk weight** of a syndrome: the least weight of a string with that syndrome. -/
def jw (s : Fin N → ZMod 2) : ℕ := wt (rep s)

theorem syn_rep (s : Fin N → ZMod 2) : syn (rep s) = s := by
  unfold rep; split_ifs <;> simp [syn_add, syn_pre, syn_ones]

theorem jw_le {x : Fin (N + 1) → ZMod 2} {s : Fin N → ZMod 2} (hx : syn x = s) : jw s ≤ wt x := by
  rw [eq_pre_or hx]
  rcases F2.eq_zero_or_eq_one (x 0) with h | h <;> rw [h] <;>
    simp only [zero_smul, add_zero, one_smul] <;>
    unfold jw rep <;> split_ifs <;> omega

theorem jw_zero : jw (0 : Fin N → ZMod 2) = 0 := by
  have := jw_le (x := (0 : Fin (N + 1) → ZMod 2)) (s := 0) (by funext j; simp [syn])
  simpa [wt] using this

theorem eq_zero_of_jw {s : Fin N → ZMod 2} (h : jw s = 0) : s = 0 := by
  have : rep s = 0 := by
    funext i; by_contra hi
    have : 0 < wt (rep s) := card_pos.2 ⟨i, by simpa using hi⟩
    rw [jw] at h; omega
  rw [← syn_rep s, this]; funext j; simp [syn]

theorem rep_zero : rep (0 : Fin N → ZMod 2) = 0 := by
  funext i; by_contra hi
  have : 0 < wt (rep (0 : Fin N → ZMod 2)) := card_pos.2 ⟨i, by simpa using hi⟩
  have := jw_zero (N := N); rw [jw] at this; omega

theorem two_jw_le (s : Fin N → ZMod 2) : 2 * jw s ≤ N + 1 := by
  have h1 := jw_le (syn_rep s)
  have h2 := jw_le (x := rep s + ones) (s := s) (by rw [syn_add, syn_rep, syn_ones, add_zero])
  have := wt_add_ones (rep s)
  unfold jw at *; omega

/-! ### The basis bijection and the fault-distance property -/

/-- The bit string `rep s + b·1`: syndrome `s`, logical bit `b`. -/
def gam (s : Fin N → ZMod 2) (b : ZMod 2) : Fin (N + 1) → ZMod 2 := rep s + b • ones

/-- The logical flip of `e` applied to the representative of the output syndrome `s'`. -/
def cflip (s' : Fin N → ZMod 2) (e : Fin (N + 1) → ZMod 2) : ZMod 2 :=
  if rep s' + e = rep (s' + syn e) then 0 else 1

/-- `rep s' + e` is one of the two strings with syndrome `s' + syn e`. -/
theorem rep_add_cases (s' : Fin N → ZMod 2) (e : Fin (N + 1) → ZMod 2) :
    rep s' + e = rep (s' + syn e) ∨ rep s' + e = rep (s' + syn e) + ones := by
  have h1 := eq_pre_or (show syn (rep s' + e) = s' + syn e by rw [syn_add, syn_rep])
  have h2 := eq_pre_or (syn_rep (s' + syn e))
  set a := (rep s' + e) 0
  set c := rep (s' + syn e) 0
  have key : rep s' + e = rep (s' + syn e) + (a + c) • ones := by
    rw [h1, h2, add_assoc, ← add_smul]
    congr 2
    rw [add_comm a c, ← add_assoc, zz, zero_add]
  rcases F2.eq_zero_or_eq_one (a + c) with h | h <;> rw [h] at key
  · left; simpa using key
  · right; simpa using key

/-- **Flipping `e`.** `gam s' b + e = gam (s' + syn e) (b + cflip s' e)`. -/
theorem gam_add (s' : Fin N → ZMod 2) (b : ZMod 2) (e : Fin (N + 1) → ZMod 2) :
    gam s' b + e = gam (s' + syn e) (b + cflip s' e) := by
  unfold gam cflip
  split_ifs with h
  · rw [add_zero, add_right_comm, h]
  · have hone := (rep_add_cases s' e).resolve_left h
    rw [add_right_comm, hone]
    funext i; simp only [Pi.add_apply, Pi.smul_apply, ones, smul_eq_mul]; ring

/-- **(FD2) for bit flips**: below the distance, a flip does not change the logical bit. -/
theorem cflip_eq_zero (s' : Fin N → ZMod 2) (e : Fin (N + 1) → ZMod 2)
    (h : jw s' + wt e + jw (s' + syn e) < N + 1) : cflip s' e = 0 := by
  unfold cflip
  split_ifs with hc
  · rfl
  · exfalso
    have hone := (rep_add_cases s' e).resolve_left hc
    have hsum : rep s' + e + rep (s' + syn e) = ones := by
      rw [hone, add_right_comm]
      have : rep (s' + syn e) + rep (s' + syn e) = 0 := by funext i; exact zz _
      rw [this, zero_add]
    have := (wt_add_le (rep s' + e) (rep (s' + syn e))).trans
      (Nat.add_le_add_right (wt_add_le (rep s') e) _)
    rw [hsum, wt_ones] at this
    unfold jw at h; omega

/-- **(FD1) for bit flips**: a flip of weight `wt e` changes the junk weight by at most `wt e`. -/
theorem jw_dist_le (s' : Fin N → ZMod 2) (e : Fin (N + 1) → ZMod 2) :
    Nat.dist (jw s') (jw (s' + syn e)) ≤ wt e := by
  have h1 : jw (s' + syn e) ≤ jw s' + wt e :=
    (jw_le (x := rep s' + e) (by rw [syn_add, syn_rep])).trans (wt_add_le _ _)
  have h2 : jw s' ≤ jw (s' + syn e) + wt e := by
    have := (jw_le (x := rep (s' + syn e) + e) (s := s') (by
      rw [syn_add, syn_rep, add_assoc]
      have : syn e + syn e = 0 := by funext j; exact zz _
      rw [this, add_zero])).trans (wt_add_le _ _)
    exact this
  unfold Nat.dist; omega

end RepetitionMemory
