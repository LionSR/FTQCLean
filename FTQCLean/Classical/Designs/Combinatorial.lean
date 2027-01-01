/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Group.Action.Defs
import FTQCLean.Classical.Designs.Fisher
import Mathlib.Tactic.Linarith

/-!
# Combinatorial `t`-designs

A **`t`-`(v, k, λ)` design** on a `v`-point set is a family `B` of `k`-subsets (blocks) such that
every `t`-subset of points lies in exactly `λ` blocks (`Designs.IsDesign`).

* **Lower `λ`'s** (`Designs.IsDesign.count_mul_choose`). For `s ≤ t`, an `s`-set `S` lies in
  `λ_s` blocks with `λ_s · C(k - s, t - s) = λ · C(v - s, t - s)`. Double count the pairs
  `(T, b)` with `S ⊆ T ⊆ b` and `|T| = t`: each block through `S` contains `C(k - s, t - s)`
  such `T` (`Designs.card_between`), and each of the `C(v - s, t - s)` sets `T ⊇ S` lies in `λ`
  blocks. So a `t`-design is an `s`-design for every `s ≤ t` (`Designs.IsDesign.mono`).
* **Block count** (`Designs.IsDesign.card_mul_choose`): `b · C(k, t) = λ · C(v, t)`.
* **Replication number** of a `2`-design (`Designs.IsDesign.rep_mul`): every point lies in `r`
  blocks with `r (k - 1) = λ (v - 1)`; with the block count, `b k = v r`.
* **Steiner triple systems** (`Designs.steiner_triple`). A `2`-`(v, 3, 1)` design has
  `v ≡ 1, 3 (mod 6)`: `2 r = v - 1` and `6 b = v (v - 1)`.
* **Fisher's inequality** (`Designs.IsDesign.card_le`): a `2`-design with `λ ≥ 1` and `k < v`
  has at least `v` blocks.
* **The Fano plane** (`Designs.isDesign_fano`) is a `2`-`(7, 3, 1)` design.
* **Complete and complementary designs** (`Designs.isDesign_powersetCard`,
  `Designs.IsDesign.compl`). All `k`-sets form a `t`-`(v, k, C(v - t, k - t))` design; the
  complements of the blocks of a `2`-`(v, k, λ)` design with `b` blocks and replication `r`
  form a `2`-`(v, v - k, b - 2r + λ)` design.
* **Derived designs** (`Designs.IsDesign.derived`). The blocks through a point `p`, with `p`
  removed, form a `(t - 1)`-`(v - 1, k - 1, λ)` design.

## References

* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 2, §5.
* T. Beth, D. Jungnickel and H. Lenz, *Design Theory*, Cambridge (1999), Ch. I.
-/

open Finset

namespace Designs

variable {ι : Type*} [DecidableEq ι]

/-- A `t`-`(v, k, λ)` design: `k`-subsets such that each `t`-subset lies in exactly `λ` of them.
Here `v` is the number of points `Fintype.card ι`. -/
structure IsDesign (t k lam : ℕ) (B : Finset (Finset ι)) : Prop where
  card_eq : ∀ b ∈ B, #b = k
  count : ∀ T : Finset ι, #T = t → #(B.filter (T ⊆ ·)) = lam

/-- **The number of `t`-sets between `S` and `U`** is `C(|U| - |S|, t - |S|)`. -/
theorem card_between {S U : Finset ι} (hSU : S ⊆ U) {t : ℕ} (hst : #S ≤ t) :
    #(U.powerset.filter fun T => S ⊆ T ∧ #T = t) = (#U - #S).choose (t - #S) := by
  rw [← card_sdiff_of_subset hSU, ← card_powersetCard]
  refine card_nbij' (· \ S) (· ∪ S) (fun T hT => ?_) (fun A hA => ?_) (fun T hT => ?_)
    (fun A hA => ?_)
  · simp only [mem_coe, mem_filter, mem_powerset] at hT
    simp only [mem_coe, mem_powersetCard]
    refine ⟨sdiff_subset_sdiff hT.1 le_rfl, ?_⟩
    rw [card_sdiff_of_subset hT.2.1, hT.2.2]
  · simp only [mem_coe, mem_powersetCard] at hA
    simp only [mem_coe, mem_filter, mem_powerset]
    have hdis : Disjoint A S := disjoint_of_subset_left hA.1 sdiff_disjoint
    refine ⟨union_subset (hA.1.trans sdiff_subset) hSU, subset_union_right, ?_⟩
    rw [card_union_of_disjoint hdis, hA.2]
    omega
  · simp only [mem_coe, mem_filter, mem_powerset] at hT
    exact sdiff_union_of_subset hT.2.1
  · simp only [mem_coe, mem_powersetCard] at hA
    have hdis : Disjoint A S := disjoint_of_subset_left hA.1 sdiff_disjoint
    exact union_sdiff_cancel_right hdis

namespace IsDesign

variable {t k lam : ℕ} {B : Finset (Finset ι)}

/-- **The lower `λ`'s of a design:** an `s`-set `S` with `s ≤ t` lies in `λ_s` blocks, where
`λ_s · C(k - s, t - s) = λ · C(v - s, t - s)`. -/
theorem count_mul_choose [Fintype ι] (hB : IsDesign t k lam B) {S : Finset ι} (hS : #S ≤ t) :
    #(B.filter (S ⊆ ·)) * (k - #S).choose (t - #S) =
      lam * (Fintype.card ι - #S).choose (t - #S) := by
  classical
  set Ts := (univ : Finset (Finset ι)).filter fun T => S ⊆ T ∧ #T = t
  set Bs := B.filter (S ⊆ ·)
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := Ts) (t := Bs)
    (r := fun T b => T ⊆ b)
  have hL : ∀ T ∈ Ts, #(Bs.bipartiteAbove (fun T b => T ⊆ b) T) = lam := by
    intro T hT
    simp only [Ts, mem_filter, mem_univ, true_and] at hT
    rw [← hB.count T hT.2]
    congr 1
    ext b
    simp only [bipartiteAbove, Bs, mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hT.1.trans h.2⟩, h.2⟩⟩
  have hR : ∀ b ∈ Bs, #(Ts.bipartiteBelow (fun T b => T ⊆ b) b) =
      (k - #S).choose (t - #S) := by
    intro b hb
    simp only [Bs, mem_filter] at hb
    rw [← hB.card_eq b hb.1, ← card_between hb.2 hS]
    congr 1
    ext T
    simp only [bipartiteBelow, Ts, mem_filter, mem_univ, true_and, mem_powerset]
    tauto
  rw [sum_congr rfl hL, sum_congr rfl hR, sum_const, sum_const] at h
  simp only [smul_eq_mul] at h
  have hTs : #Ts = (Fintype.card ι - #S).choose (t - #S) := by
    rw [← card_univ, ← card_between (subset_univ S) hS]
    congr 1
  rw [← hTs, mul_comm lam, h]

/-- **The block count** `b · C(k, t) = λ · C(v, t)`. -/
theorem card_mul_choose [Fintype ι] (hB : IsDesign t k lam B) :
    #B * k.choose t = lam * (Fintype.card ι).choose t := by
  have := hB.count_mul_choose (S := ∅) (by simp)
  simpa using this

/-- **A `t`-design is an `s`-design for every `s ≤ t`**, with `λ_s` determined by
`λ_s · C(k - s, t - s) = λ · C(v - s, t - s)`. -/
theorem mono [Fintype ι] (hB : IsDesign t k lam B) {s lam' : ℕ} (hst : s ≤ t) (htk : t ≤ k)
    (hlam : lam' * (k - s).choose (t - s) = lam * (Fintype.card ι - s).choose (t - s)) :
    IsDesign s k lam' B := by
  refine ⟨hB.card_eq, fun S hS => ?_⟩
  have h := hB.count_mul_choose (S := S) (by omega)
  rw [hS] at h
  have hpos : 0 < (k - s).choose (t - s) := Nat.choose_pos (by omega)
  exact Nat.eq_of_mul_eq_mul_right hpos (h.trans hlam.symm)

/-- **The replication number of a `2`-design:** each point lies in `r` blocks with
`r (k - 1) = λ (v - 1)`. -/
theorem rep_mul [Fintype ι] (hB : IsDesign 2 k lam B) (x : ι) :
    #(B.filter (x ∈ ·)) * (k - 1) = lam * (Fintype.card ι - 1) := by
  have := hB.count_mul_choose (S := {x}) (by simp)
  simpa [singleton_subset_iff] using this

/-- **Each block lies in `B` once per point**: `b k = ∑_x r_x`. -/
theorem card_mul_eq_sum [Fintype ι] (hB : IsDesign t k lam B) :
    #B * k = ∑ x : ι, #(B.filter (x ∈ ·)) := by
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := B) (t := univ)
    (r := fun b x => x ∈ b)
  rw [sum_congr rfl fun b hb => (show #(univ.bipartiteAbove (fun b x => x ∈ b) b) = k by
    rw [← hB.card_eq b hb]
    congr 1
    ext x
    simp [bipartiteAbove]), sum_const] at h
  simp only [smul_eq_mul] at h
  rw [h]
  rfl

end IsDesign

/-- **Steiner triple systems:** if a `2`-`(v, 3, 1)` design exists on `v ≥ 1` points then
`v ≡ 1` or `3 (mod 6)`. -/
theorem steiner_triple [Fintype ι] {B : Finset (Finset ι)} (hB : IsDesign 2 3 1 B)
    (hv : 1 ≤ Fintype.card ι) :
    Fintype.card ι % 6 = 1 ∨ Fintype.card ι % 6 = 3 := by
  obtain ⟨x⟩ : Nonempty ι := Fintype.card_pos_iff.1 hv
  have hr := hB.rep_mul x
  have hb := hB.card_mul_choose
  set v := Fintype.card ι
  simp only [show (3 : ℕ) - 1 = 2 from rfl, one_mul] at hr
  have h3 : (3 : ℕ).choose 2 = 3 := rfl
  have hv2 : v.choose 2 * 2 = v * (v - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.div_mul_cancel (Nat.even_mul_pred_self v).two_dvd
  rw [h3, one_mul] at hb
  -- `v` is odd and `6 ∣ v (v - 1)`
  have h6 : #B * 6 = v * (v - 1) := by rw [← hv2, ← hb]; ring
  rcases Nat.even_or_odd v with he | ho
  · exfalso
    obtain ⟨m, hm⟩ := he
    omega
  · have : 3 ∣ v * (v - 1) := ⟨#B * 2, by rw [← h6]; ring⟩
    rcases (Nat.Prime.dvd_mul Nat.prime_three).1 this with h | h <;>
      · obtain ⟨m, hm⟩ := ho
        omega

/-- **Derived designs:** the blocks through `p`, with `p` removed, form a
`(t - 1)`-`(v - 1, k - 1, λ)` design on the remaining points. -/
theorem IsDesign.derived {t k lam : ℕ} {B : Finset (Finset ι)}
    (hB : IsDesign (t + 1) (k + 1) lam B) (p : ι) :
    IsDesign t k lam ((B.filter (p ∈ ·)).image fun b => b.subtype (· ≠ p)) := by
  have hinj : Set.InjOn (fun b : Finset ι => b.subtype (· ≠ p)) (B.filter (p ∈ ·) : Set _) := by
    intro b1 h1 b2 h2 h
    simp only [coe_filter, Set.mem_ofPred_eq] at h1 h2
    ext x
    by_cases hx : x = p
    · subst hx
      simp [h1.2, h2.2]
    · have := congrArg (fun s => (⟨x, hx⟩ : {x // x ≠ p}) ∈ s) h
      simpa [mem_subtype] using this
  refine ⟨fun b hb => ?_, fun T hT => ?_⟩
  · obtain ⟨b, hb', rfl⟩ := mem_image.1 hb
    have hb := mem_filter.1 hb'
    rw [card_subtype, filter_ne', card_erase_of_mem hb.2, hB.card_eq b hb.1, Nat.add_sub_cancel]
  · rw [filter_image, card_image_of_injOn (hinj.mono (coe_subset.2 (filter_subset _ _)))]
    have hT' : #(insert p (T.map (Function.Embedding.subtype _))) = t + 1 := by
      rw [card_insert_of_notMem (by simp), card_map, hT]
    rw [← hB.count _ hT', filter_filter]
    refine congrArg card (filter_congr fun b _ => ?_)
    constructor
    · rintro ⟨hp, hTb⟩
      refine insert_subset hp fun y hy => ?_
      obtain ⟨x, hx, rfl⟩ := mem_map.1 hy
      exact mem_subtype.1 (hTb hx)
    · intro h
      exact ⟨h (mem_insert_self _ _),
        fun x hx => mem_subtype.2 (h (mem_insert_of_mem (mem_map_of_mem _ hx)))⟩

/-- **A covering with the right number of blocks is a design.** If every `t`-set lies in at least
one `k`-block and `b · C(k, t) ≤ C(v, t)`, then every `t`-set lies in exactly one block. -/
theorem isDesign_of_cover [Fintype ι] {t k : ℕ} {B : Finset (Finset ι)}
    (hk : ∀ b ∈ B, #b = k) (hcov : ∀ T : Finset ι, #T = t → ∃ b ∈ B, T ⊆ b)
    (hcard : #B * k.choose t ≤ (Fintype.card ι).choose t) : IsDesign t k 1 B := by
  classical
  set Ts := (univ : Finset ι).powersetCard t
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := Ts) (t := B)
    (r := fun T b => T ⊆ b)
  have hR : ∀ b ∈ B, #(Ts.bipartiteBelow (fun T b => T ⊆ b) b) = k.choose t := by
    intro b hb
    rw [← hk b hb, ← card_powersetCard]
    congr 1
    ext T
    simp only [bipartiteBelow, Ts, mem_filter, mem_powersetCard, subset_univ, true_and]
    tauto
  rw [sum_congr rfl hR, sum_const, smul_eq_mul] at h
  have hTs : #Ts = (Fintype.card ι).choose t := by rw [card_powersetCard, card_univ]
  have hge : ∀ T ∈ Ts, 1 ≤ #(B.bipartiteAbove (fun T b => T ⊆ b) T) := by
    intro T hT
    obtain ⟨b, hb, hTb⟩ := hcov T (mem_powersetCard.1 hT).2
    exact card_pos.2 ⟨b, mem_filter.2 ⟨hb, hTb⟩⟩
  have hsum : ∑ T ∈ Ts, 1 = ∑ T ∈ Ts, #(B.bipartiteAbove (fun T b => T ⊆ b) T) := by
    refine le_antisymm (sum_le_sum hge) ?_
    rw [h, sum_const, smul_eq_mul, mul_one, hTs]
    exact hcard
  have heq := (sum_eq_sum_iff_of_le hge).1 hsum
  refine ⟨hk, fun T hT => ?_⟩
  exact (heq T (mem_powersetCard.2 ⟨subset_univ _, hT⟩)).symm

/-- **Fisher's inequality:** a `2`-`(v, k, λ)` design with `λ ≥ 1` and `k < v` has at least `v`
blocks. -/
theorem IsDesign.card_le [Fintype ι] {k lam : ℕ} {B : Finset (Finset ι)} (hB : IsDesign 2 k lam B)
    (hv : 2 ≤ Fintype.card ι) (hlam : 1 ≤ lam) (hkv : k < Fintype.card ι) :
    Fintype.card ι ≤ #B := by
  refine Fisher.card_le_of_design hv hlam hB.card_eq hkv fun x y hxy => ?_
  rw [← hB.count {x, y} (card_pair hxy)]
  refine congrArg card (filter_congr fun b _ => ?_)
  rw [insert_subset_iff, singleton_subset_iff]

/-- The lines of the **Fano plane** on `𝔽₂³ \ {0}`, labelled `0, …, 6`. -/
def fano : Finset (Finset (Fin 7)) :=
  {{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {1, 3, 5}, {1, 4, 6}, {2, 3, 6}, {2, 4, 5}}

/-- **The Fano plane is a `2`-`(7, 3, 1)` design**, the smallest Steiner triple system. -/
theorem isDesign_fano : IsDesign 2 3 1 fano := by
  refine ⟨fun b hb => ?_, fun T hT => ?_⟩
  · simp only [fano, mem_insert, mem_singleton] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 hT
    fin_cases x <;> fin_cases y <;> first | exact absurd rfl hxy | rfl

/-! ### Complete and complementary designs -/

/-- **The complete design:** all `k`-subsets form a `t`-`(v, k, C(v - t, k - t))` design. -/
theorem isDesign_powersetCard [Fintype ι] {t k : ℕ} (htk : t ≤ k) :
    IsDesign t k ((Fintype.card ι - t).choose (k - t)) ((univ : Finset ι).powersetCard k) := by
  refine ⟨fun b hb => (mem_powersetCard.1 hb).2, fun T hT => ?_⟩
  rw [← card_univ, ← hT, ← card_between (subset_univ T) (by omega : #T ≤ k)]
  congr 1
  ext b
  simp only [mem_filter, mem_powersetCard, subset_univ, true_and, mem_powerset]
  tauto

/-- **The complementary design.** If `B` is a `2`-`(v, k, λ)` design with `b` blocks and
replication number `r`, the complements of its blocks form a `2`-`(v, v - k, b - 2r + λ)`
design: a block avoids both of two points unless it contains one of them, and
`r + r - λ` blocks do. -/
theorem IsDesign.compl [Fintype ι] {k lam r : ℕ} {B : Finset (Finset ι)}
    (hB : IsDesign 2 k lam B) (hr : ∀ x, #(B.filter (x ∈ ·)) = r) :
    IsDesign 2 (Fintype.card ι - k) (#B + lam - 2 * r) (B.image (fun b => bᶜ)) := by
  refine ⟨fun b hb => ?_, fun T hT => ?_⟩
  · obtain ⟨c, hc, rfl⟩ := mem_image.1 hb
    rw [card_compl, hB.card_eq c hc]
  · obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 hT
    rw [filter_image, card_image_of_injective _ compl_injective]
    have hxy2 := hB.count {x, y} (card_pair hxy)
    have hu := card_union_add_card_inter (B.filter (x ∈ ·)) (B.filter (y ∈ ·))
    rw [← filter_or, ← filter_and, hr, hr] at hu
    have hi : (B.filter fun b => x ∈ b ∧ y ∈ b) = B.filter ({x, y} ⊆ ·) := by
      congr 1
      ext b
      simp [insert_subset_iff]
    have hc := card_filter_add_card_filter_not (s := B) (fun b => x ∈ b ∨ y ∈ b)
    have hn : (B.filter fun b => {x, y} ⊆ bᶜ) = B.filter fun b => ¬ (x ∈ b ∨ y ∈ b) := by
      congr 1
      ext b
      simp [insert_subset_iff, mem_compl]
    rw [hn]
    rw [hi, hxy2] at hu
    omega

end Designs
