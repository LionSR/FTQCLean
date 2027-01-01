/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Reports.Sizing

/-!
# Executable enumerative coding for sparse masks

Order the shells by size. Within a shell, order subsets colexicographically
using the combinatorial number system. Recover the shell, and then each
index, by binary search. No search over all masks or all positions occurs.
This implementation works directly with natural numbers and lists.
-/

namespace SparseReports.Enumerative

variable {k n r x t : ℕ}

/-- Locate the last index where a monotone function is at most `r`,
in a half - open interval. Fuel is measured in bisections. -/
def search (f : ℕ → ℕ) (r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | a + 1, lo, hi =>
    let mid := (lo + hi) / 2
    if f mid ≤ r then search f r a mid hi else search f r a lo mid

theorem search_eq {f : ℕ → ℕ} (hf : Monotone f) (hl : f x ≤ r) (hu : r < f (x + 1))
    {a lo hi : ℕ} (hlo : lo ≤ x) (hhi : x < hi) (ha : hi - lo ≤ 2 ^ a) :
    search f r a lo hi = x := by
  induction a generalizing lo hi with
  | zero => simp only [search,pow_zero] at *; omega
  | succ a ih =>
    rw [pow_succ] at ha
    simp only [search]
    split
    · rename_i h
      have he : (lo + hi) / 2 ≤ x := Nat.le_of_not_lt fun hg => hu.not_ge ((hf hg).trans h)
      exact ih he hhi (by omega)
    · rename_i h
      have he : x < (lo + hi) / 2 := lt_of_not_ge fun hg => h ((hf hg).trans hl)
      exact ih hlo he (by omega)

/-- Bisection within `[0,n)`. -/
def locate (f : ℕ → ℕ) (r n : ℕ) : ℕ := search f r (Nat.clog 2 n) 0 n

theorem locate_eq {f : ℕ → ℕ} (hf : Monotone f) (hl : f x ≤ r) (hu : r < f (x + 1))
    (hx : x < n) : locate f r n = x :=
  search_eq hf hl hu (Nat.zero_le x) hx (by rw [Nat.sub_zero]; exact Nat.le_pow_clog (by decide) _)

/-- Rank within the shell, with indices listed largest first. -/
def rank : List ℕ → ℕ
  | [] => 0
  | a :: xs => Nat.chooseFast a (xs.length + 1) + rank xs

theorem rank_lt {xs : List ℕ} (hs : xs.Pairwise (· > ·)) (hn : ∀ i ∈ xs, i < n) :
    rank xs < Nat.chooseFast n xs.length := by
  induction xs generalizing n with
  | nil => simp [rank,Nat.chooseFast_eq]
  | cons a xs ih =>
    have ha := hn a (by simp)
    have h := ih (List.pairwise_cons.mp hs).2 (List.pairwise_cons.mp hs).1
    rw [rank,List.length_cons,Nat.chooseFast_eq,Nat.chooseFast_eq]
    rw [Nat.chooseFast_eq] at h
    refine lt_of_lt_of_le ?_ (Nat.choose_le_choose _ ha)
    rw [Nat.choose_succ_succ,Nat.succ_eq_add_one]
    omega

/-- Decode a rank in a fixed shell. -/
def unrank : ℕ → ℕ → ℕ → List ℕ
  | _, 0, _ => []
  | n, k + 1, r =>
    let a := locate (fun i => Nat.chooseFast i (k + 1)) r n
    a :: unrank a k (r - Nat.chooseFast a (k + 1))

theorem unrank_rank {xs : List ℕ} (hs : xs.Pairwise (· > ·)) (hn : ∀ i ∈ xs, i < n) :
    unrank n xs.length (rank xs) = xs := by
  induction xs generalizing n with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨ha,hb⟩ := List.pairwise_cons.mp hs
    have he : locate (fun i => Nat.chooseFast i (xs.length + 1)) (rank (a::xs)) n = a := by
      refine locate_eq ?_ (by rw [rank]; omega) (rank_lt hs ?_) (hn _ (by simp))
      · intro i j h
        simp only [Nat.chooseFast_eq]
        exact Nat.choose_le_choose _ h
      · simp only [List.mem_cons]
        rintro i (rfl|hi)
        · omega
        · exact Nat.lt_succ_of_lt (ha i hi)
    rw [List.length_cons, unrank]
    dsimp only
    rw [he,rank,Nat.add_sub_cancel_left,ih hb ha]

/-- Prefix volume and size of the following shell. A single pass
computes both with one multiply and one exact division per step. -/
def row (n : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,1)
  | k + 1 =>
    let p := row n k
    (p.1 + p.2, p.2 * (n - k) / (k + 1))

theorem row_snd (n k : ℕ) : (row n k).2 = n.choose k := by
  induction k with
  | zero => simp [row]
  | succ k ih =>
    simp only [row,ih,← Nat.choose_succ_right_eq]
    exact Nat.mul_div_cancel _ (Nat.succ_pos _)

/-- Offset of rank zero for inputs of size `k`. -/
def offset (n k : ℕ) := (row n k).1

theorem offset_succ (n k : ℕ) : offset n (k + 1) = offset n k + Nat.chooseFast n k := by
  simp only [offset,row,row_snd,Nat.chooseFast_eq]

theorem offset_mono (n : ℕ) : Monotone (offset n) :=
  monotone_nat_of_le_succ fun k => by rw [offset_succ]; omega

theorem offset_volume (n t : ℕ) : offset n (t + 1) = hammingBallCard 2 n t := by
  induction t with
  | zero => simp [offset,row,hammingBallCard]
  | succ t ih =>
    rw [offset_succ,ih,Nat.chooseFast_eq,hammingBallCard_succ]
    simp

/-- Index in the disjoint union of shells. -/
def pack (n : ℕ) (xs : List ℕ) := offset n xs.length + rank xs

theorem pack_bound {xs : List ℕ} (hs : xs.Pairwise (· > ·)) (hn : ∀ i ∈ xs, i < n)
    (ht : xs.length ≤ t) : pack n xs < hammingBallCard 2 n t := by
  rw [← offset_volume]
  refine lt_of_lt_of_le ?_ (offset_mono n (Nat.succ_le_succ ht))
  rw [offset_succ,pack]
  exact Nat.add_lt_add_left (rank_lt hs hn) _

/-- Read the size and list of positions. -/
def unpack (n t r : ℕ) : List ℕ :=
  let k := locate (offset n) r (t + 1)
  unrank n k (r - offset n k)

theorem unpack_pack {xs : List ℕ} (hs : xs.Pairwise (· > ·)) (hn : ∀ i ∈ xs, i < n)
    (ht : xs.length ≤ t) : unpack n t (pack n xs) = xs := by
  have h : locate (offset n) (pack n xs) (t + 1) = xs.length :=
    locate_eq (offset_mono n) (Nat.le_add_right _ _)
      (by rw [offset_volume]; exact pack_bound hs hn le_rfl) (Nat.lt_succ_of_le ht)
  simp only [unpack,h]
  rw [pack,Nat.add_sub_cancel_left,unrank_rank hs hn]

end SparseReports.Enumerative
