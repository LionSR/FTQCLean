/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.SelfDual.NordstromRobinson

/-!
# Exact values of `A(n, d)` from the Golay and Nordstrom–Robinson codes

`A(n, d)` is the largest size of a binary code of length `n` and minimum distance `d`. We pin
down six values (`SmallCodes.A_24_8`, …):

| `n` | `d` | `A(n, d)` | construction | upper bound |
|-----|-----|-----------|--------------|-------------|
| 24 | 8 | 4096 | extended Golay code | puncture, then `A(23, 7)` |
| 23 | 7 | 4096 | punctured Golay code | linear programming |
| 23 | 8 | 2048 | shortened Golay code | linear programming |
| 22 | 8 | 1024 | twice shortened Golay code | linear programming |
| 15 | 5 | 256 | punctured Nordstrom–Robinson code | linear programming |
| 15 | 6 | 128 | shortened Nordstrom–Robinson code | linear programming |

together with `A(16, 6) = 256` (`NordstromRobinson.A_16_6`).

**Puncturing and shortening** (`SmallCodes.puncture`, `SmallCodes.shorten`). Deleting the last
coordinate of a code of minimum distance `d + 1 ≥ 2` keeps its size and lowers the distance by at
most one. Keeping the words with the more common last symbol and deleting it keeps at least half
of the code and the distance.

**Linear programming** (`SmallCodes.lp_bound`). Each upper bound is the Delsarte bound
(`Delsarte.card_mul_le`) with an explicit nonnegative integer combination `F = ∑ g_k K_k` with
`F(i) ≤ 0` for `d ≤ i ≤ n` and `F(0) = A g_0`; the finitely many Krawtchouk evaluations are checked
by `decide`.

## References

* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 17, §4 and
  Appendix A, Table A.
-/

open Finset Module GolayDesign

namespace LinearCode.SmallCodes

/-- `C` has minimum distance at least `d`. -/
def IsCode {n : ℕ} (d : ℕ) (C : Finset (Fin n → ZMod 2)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y

/-- `A(n, d) = M`: there is a code of size `M`, and no larger one. -/
def MaxSize (n d M : ℕ) : Prop :=
  (∃ C : Finset (Fin n → ZMod 2), #C = M ∧ IsCode d C) ∧
    ∀ C : Finset (Fin n → ZMod 2), IsCode d C → #C ≤ M

theorem IsCode.mono {n d : ℕ} {C C' : Finset (Fin n → ZMod 2)} (h : IsCode d C) (hC : C' ⊆ C) :
    IsCode d C' := fun x hx y hy => h x (hC hx) y (hC hy)

/-- A code of size at least `M` contains one of size exactly `M`. -/
theorem exists_card_eq {n d M : ℕ} {C : Finset (Fin n → ZMod 2)} (h : IsCode d C)
    (hM : M ≤ #C) : ∃ C' : Finset (Fin n → ZMod 2), #C' = M ∧ IsCode d C' := by
  obtain ⟨C', hC', hcard⟩ := exists_subset_card_eq hM
  exact ⟨C', hcard, h.mono hC'⟩

/-! ### Puncturing and shortening -/

/-- The distance splits off the last coordinate. -/
theorem hammingDist_init {n : ℕ} (x y : Fin (n + 1) → ZMod 2) :
    hammingDist x y = hammingDist (Fin.init x) (Fin.init y) +
      if x (Fin.last n) = y (Fin.last n) then 0 else 1 := by
  simp only [hammingDist, card_filter]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.init]
  congr 1
  by_cases h : x (Fin.last n) = y (Fin.last n) <;> simp [h]

/-- **Puncturing.** -/
theorem puncture {n d : ℕ} {C : Finset (Fin (n + 1) → ZMod 2)} (hC : IsCode (d + 1) C)
    (hd : 1 ≤ d) : #(C.image Fin.init) = #C ∧ IsCode d (C.image Fin.init) := by
  constructor
  · refine card_image_of_injOn fun x hx y hy hxy => ?_
    by_contra hne
    have h1 := hC x hx y hy hne
    rw [hammingDist_init, show Fin.init x = Fin.init y from hxy, hammingDist_self] at h1
    split_ifs at h1 <;> omega
  · intro x' hx' y' hy' hne
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hx'
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hy'
    have h1 := hC x hx y hy fun h => hne (by rw [h])
    rw [hammingDist_init] at h1
    split_ifs at h1 <;> omega

/-- The words with a given last symbol, with that symbol deleted. -/
theorem shorten_fixed {n d : ℕ} {C : Finset (Fin (n + 1) → ZMod 2)} (hC : IsCode d C)
    (a : ZMod 2) :
    #((C.filter fun x => x (Fin.last n) = a).image Fin.init) =
        #(C.filter fun x => x (Fin.last n) = a) ∧
      IsCode d ((C.filter fun x => x (Fin.last n) = a).image Fin.init) := by
  constructor
  · refine card_image_of_injOn fun x hx y hy hxy => ?_
    simp only [coe_filter, Set.mem_ofPred_eq] at hx hy
    rw [← Fin.snoc_init_self x, ← Fin.snoc_init_self y, hx.2, hy.2]
    rw [show Fin.init x = Fin.init y from hxy]
  · intro x' hx' y' hy' hne
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hx'
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hy'
    rw [mem_filter] at hx hy
    have h1 := hC x hx.1 y hy.1 fun h => hne (by rw [h])
    rw [hammingDist_init, hx.2, hy.2] at h1
    simpa using h1

/-- **Shortening** keeps at least half of the code. -/
theorem shorten {n d : ℕ} {C : Finset (Fin (n + 1) → ZMod 2)} (hC : IsCode d C) :
    ∃ S : Finset (Fin n → ZMod 2), #C ≤ 2 * #S ∧ IsCode d S := by
  have hsplit := card_filter_add_card_filter_not (s := C) fun x => x (Fin.last n) = 0
  have h1 : (C.filter fun x => ¬ x (Fin.last n) = 0) = C.filter fun x => x (Fin.last n) = 1 :=
    filter_congr fun x _ => ⟨F2.eq_one_of_ne_zero, fun h => by rw [h]; decide⟩
  rw [h1] at hsplit
  obtain ⟨c0, i0⟩ := shorten_fixed hC 0
  obtain ⟨c1, i1⟩ := shorten_fixed hC 1
  rcases le_total (#(C.filter fun x => x (Fin.last n) = 1))
    (#(C.filter fun x => x (Fin.last n) = 0)) with h | h
  · exact ⟨_, by omega, i0⟩
  · exact ⟨_, by omega, i1⟩

/-! ### Linear programming certificates -/

/-- **The Delsarte bound with an integer certificate.** -/
theorem lp_bound {n d M : ℕ} (g : ℕ → ℤ) (m : ℕ) (hg : ∀ k ∈ range (m + 1), 0 ≤ g k)
    (hg0 : 0 < g 0) (hF : ∀ i ∈ Icc d n, ∑ k ∈ range (m + 1), g k * krawtchouk 1 n k i ≤ 0)
    (hF0 : ∑ k ∈ range (m + 1), g k * krawtchouk 1 n k 0 = M * g 0)
    (C : Finset (Fin n → ZMod 2)) (hC : IsCode d C) : #C ≤ M := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · simp
  have h := Delsarte.card_mul_le C hne hC m (fun k => (g k : ℝ))
    (fun k hk _ => by exact_mod_cast hg k hk)
    (fun i hi hin => by
      rw [Fintype.card_fin] at hin ⊢
      exact_mod_cast hF i (mem_Icc.2 ⟨hi, hin⟩))
  rw [Fintype.card_fin] at h
  have h0 : ∑ k ∈ range (m + 1), (g k : ℝ) * (krawtchouk 1 n k 0 : ℝ) = M * g 0 := by
    exact_mod_cast hF0
  rw [h0] at h
  have hg0' : (0 : ℝ) < g 0 := by exact_mod_cast hg0
  have : (#C : ℝ) ≤ M := le_of_mul_le_mul_right h hg0'
  exact_mod_cast this

/-- Certificate for `A(23, 7) ≤ 4096`. -/
def g23_7 : ℕ → ℤ := fun k =>
  [1456, 840, 385, 196, 60, 25, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 25, 60, 196, 385, 840,
    1456].getD k 0

theorem bound_23_7 (C : Finset (Fin 23 → ZMod 2)) (hC : IsCode 7 C) : #C ≤ 4096 :=
  lp_bound g23_7 23 (by decide) (by decide) (by decide) (by decide) C hC

/-- Certificate for `A(23, 8) ≤ 2048`. -/
def g23_8 : ℕ → ℤ := fun k =>
  [18216, 12672, 5595, 2500, 926, 316, 27, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 145, 332, 754, 1428,
    3465].getD k 0

theorem bound_23_8 (C : Finset (Fin 23 → ZMod 2)) (hC : IsCode 8 C) : #C ≤ 2048 :=
  lp_bound g23_8 22 (by decide) (by decide) (by decide) (by decide) C hC

/-- Certificate for `A(22, 8) ≤ 1024`. -/
def g22_8 : ℕ → ℤ := fun k =>
  [157696, 83160, 37260, 16223, 4892, 1496, 0, 0, 0, 0, 0, 0, 0, 88, 0, 0, 0, 0, 740, 673,
    2164].getD k 0

theorem bound_22_8 (C : Finset (Fin 22 → ZMod 2)) (hC : IsCode 8 C) : #C ≤ 1024 :=
  lp_bound g22_8 20 (by decide) (by decide) (by decide) (by decide) C hC

/-- Certificate for `A(15, 5) ≤ 256`. -/
def g15_5 : ℕ → ℤ := fun k =>
  [3640, 2345, 1160, 560, 216, 45, 0, 0, 0, 1, 0, 0, 80, 325, 616, 1680].getD k 0

theorem bound_15_5 (C : Finset (Fin 15 → ZMod 2)) (hC : IsCode 5 C) : #C ≤ 256 :=
  lp_bound g15_5 15 (by decide) (by decide) (by decide) (by decide) C hC

/-- Certificate for `A(15, 6) ≤ 128`. -/
def g15_6 : ℕ → ℤ := fun k => [5460, 3276, 1404, 573, 127, 0, 0, 0, 0, 0, 0, 29, 51].getD k 0

theorem bound_15_6 (C : Finset (Fin 15 → ZMod 2)) (hC : IsCode 6 C) : #C ≤ 128 :=
  lp_bound g15_6 12 (by decide) (by decide) (by decide) (by decide) C hC

/-! ### The codes -/

/-- An equivalence of coordinates preserves distances. -/
theorem hammingDist_comp_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (x y : β → ZMod 2) : hammingDist (x ∘ e) (y ∘ e) = hammingDist x y := by
  unfold hammingDist
  refine card_bij (fun i _ => e i) (fun i hi => ?_) (fun i _ j _ h => e.injective h)
    (fun j hj => ⟨e.symm j, ?_, by simp⟩)
  · simpa using hi
  · simpa using hj

/-- The extended Golay code, on `Fin 24`. -/
theorem exists_golay : ∃ C : Finset (Fin 24 → ZMod 2), #C = 4096 ∧ IsCode 8 C := by
  obtain ⟨C, hk, _, _, h8⟩ := CyclicCode.QR.exists_extendedGolay
  have h24 : Fintype.card (Option (ZMod 23)) = 24 := by simp
  let e : Fin 24 ≃ Option (ZMod 23) := (Fintype.equivFinOfCardEq h24).symm
  refine ⟨(words C).image fun x => x ∘ e, ?_, ?_⟩
  · rw [card_image_of_injective _ fun x y h => ?_, card_words, hk]
    · rfl
    · funext i
      have := congrFun h (e.symm i)
      simpa using this
  · intro x' hx' y' hy' hne
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hx'
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hy'
    rw [hammingDist_comp_equiv, hammingDist_eq_hammingNorm]
    rw [mem_words] at hx hy
    refine h8 _ (C.add_mem (C.neg_mem hx) hy) fun h => hne ?_
    rw [neg_add_eq_zero] at h
    rw [h]

/-- **`A(24, 8) = 4096`.** -/
theorem A_24_8 : MaxSize 24 8 4096 := by
  refine ⟨exists_golay, fun C hC => ?_⟩
  obtain ⟨hcard, hP⟩ := puncture (d := 7) hC (by norm_num)
  rw [← hcard]
  exact bound_23_7 _ hP

/-- **`A(23, 7) = 4096`.** -/
theorem A_23_7 : MaxSize 23 7 4096 := by
  refine ⟨?_, bound_23_7⟩
  obtain ⟨C, hcard, hC⟩ := exists_golay
  obtain ⟨hcard', hP⟩ := puncture (d := 7) hC (by norm_num)
  exact ⟨_, hcard'.trans hcard, hP⟩

/-- **`A(23, 8) = 2048`.** -/
theorem A_23_8 : MaxSize 23 8 2048 := by
  refine ⟨?_, bound_23_8⟩
  obtain ⟨C, hcard, hC⟩ := exists_golay
  obtain ⟨S, hS, hSC⟩ := shorten hC
  exact exists_card_eq hSC (by omega)

/-- **`A(22, 8) = 1024`.** -/
theorem A_22_8 : MaxSize 22 8 1024 := by
  refine ⟨?_, bound_22_8⟩
  obtain ⟨C, hcard, hC⟩ := exists_golay
  obtain ⟨S, hS, hSC⟩ := shorten hC
  obtain ⟨S', hS', hSC'⟩ := shorten hSC
  exact exists_card_eq hSC' (by omega)

/-- **`A(15, 5) = 256`.** -/
theorem A_15_5 : MaxSize 15 5 256 := by
  refine ⟨?_, bound_15_5⟩
  obtain ⟨C, hcard, hC⟩ := NordstromRobinson.exists_nordstromRobinson
  obtain ⟨hcard', hP⟩ := puncture (d := 5) hC (by norm_num)
  exact ⟨_, hcard'.trans hcard, hP⟩

/-- **`A(15, 6) = 128`.** -/
theorem A_15_6 : MaxSize 15 6 128 := by
  refine ⟨?_, bound_15_6⟩
  obtain ⟨C, hcard, hC⟩ := NordstromRobinson.exists_nordstromRobinson
  obtain ⟨S, hS, hSC⟩ := shorten hC
  exact exists_card_eq hSC (by omega)

/-- **`A(16, 6) = 256`**, restated. -/
theorem A_16_6 : MaxSize 16 6 256 :=
  NordstromRobinson.A_16_6

end LinearCode.SmallCodes
