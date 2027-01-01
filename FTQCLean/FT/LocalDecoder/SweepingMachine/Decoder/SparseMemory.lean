/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepingMachine.Environment.PowerLawMemory
import FTQCLean.FT.LocalDecoder.SweepingMachine.Decoder.ScaleEvents

/-!
# The local memory for noise that is controlled on sparse sets

`physical_invariant_memory` assumes local stochastic noise: for **every** set `S` of locations the
probability that all of `S` is faulty is at most `p ^ #S`. Here this is assumed only for sparse
sets.

* `IsSpread q i S`: `S` has `2 ^ i` locations and is a tree. The two halves of a set of the level
  `k + 1` have a distance of more than `128 ^ (q k) / 2` in space-time.
* `exists_tree_of_badAt`: if a point remains after `q i` levels of `BoxHierarchy.lean`, the faults
  contain such a set, from a list `trees q V i u` that does not depend on the faults.
* `sum_physicalFails_le_of_spread`: **if `P (S ⊆ Φ) ≤ p ^ #S` for these sets, the memory fails with
  probability at most `(T+1) L² (2^(54 + 21 q) p) ^ (2 ^ i)`.**
* `IsSpread.sum_powerLaw_le`: the sum of a power law over a set of this kind is bounded, although it
  is not bounded over all sets.
-/

open Finset

namespace LocalDecoder.Sweep.Circuit

open Torus Memory Memory.Invariant Peeling UnionFind
open Toric.Extraction (Slot)

variable {L T : ℕ} [NeZero L]

/-! ### Sparse sets -/

/-- **Trees of separated locations.** -/
def IsSpread (q : ℕ) : ℕ → Finset (Fin T × Slot L) → Prop
  | 0, S => ∃ l, S = {l}
  | i + 1, S => ∃ S₁ S₂, IsSpread q i S₁ ∧ IsSpread q i S₂ ∧ S = S₁ ∪ S₂ ∧
      ∀ a ∈ S₁, ∀ b ∈ S₂, ¬ Nr₂ (128 ^ (q * i) / 2) (placeOf a) (placeOf b)

theorem IsSpread.card_eq {q i : ℕ} {S : Finset (Fin T × Slot L)} (h : IsSpread q i S) :
    #S = 2 ^ i := by
  induction i generalizing S with
  | zero => obtain ⟨l, rfl⟩ := h; simp
  | succ i ih =>
    obtain ⟨S₁, S₂, h1, h2, rfl, h3⟩ := h
    rw [card_union_of_disjoint (disjoint_left.2 fun a ha hb => h3 a ha a hb (nr₂_refl _ _)), ih h1,
      ih h2]
    ring

/-- A sum over a sparse set, by the distance to one of its elements. -/
theorem IsSpread.sum_erase_le {q i : ℕ} {S : Finset (Fin T × Slot L)} (h : IsSpread q i S)
    {a : Fin T × Slot L} (ha : a ∈ S) {g : Fin T × Slot L → ℝ} {G : ℕ → ℝ} (hg0 : ∀ b, 0 ≤ g b)
    (hg : ∀ b k, ¬ Nr₂ (128 ^ (q * k) / 2) (placeOf a) (placeOf b) → g b ≤ G k) :
    ∑ b ∈ S.erase a, g b ≤ ∑ k ∈ range i, 2 ^ k * G k := by
  induction i generalizing S with
  | zero => obtain ⟨l, rfl⟩ := h; rw [mem_singleton.1 ha]; simp
  | succ i ih =>
    have key : ∀ S₁ S₂ : Finset (Fin T × Slot L), IsSpread q i S₁ → IsSpread q i S₂ → a ∈ S₁ →
        (∀ b ∈ S₂, ¬ Nr₂ (128 ^ (q * i) / 2) (placeOf a) (placeOf b)) →
          ∑ b ∈ (S₁ ∪ S₂).erase a, g b ≤ ∑ k ∈ range (i + 1), 2 ^ k * G k := by
      intro S₁ S₂ h1 h2 ha1 h3
      have h4 : (S₁ ∪ S₂).erase a ⊆ S₁.erase a ∪ S₂ := fun b hb => by
        obtain ⟨hb1, hb2⟩ := mem_erase.1 hb
        rcases mem_union.1 hb2 with h | h
        exacts [mem_union_left _ (mem_erase.2 ⟨hb1, h⟩), mem_union_right _ h]
      calc _ ≤ ∑ b ∈ S₁.erase a ∪ S₂, g b := sum_le_sum_of_subset_of_nonneg h4 fun b _ _ => hg0 b
        _ ≤ ∑ b ∈ S₁.erase a, g b + ∑ b ∈ S₂, g b := by
            rw [← sum_union_inter]
            exact le_add_of_nonneg_right (sum_nonneg fun b _ => hg0 b)
        _ ≤ ∑ k ∈ range i, 2 ^ k * G k + #S₂ * G i := by
            rw [← nsmul_eq_mul]
            exact add_le_add (ih h1 ha1) (sum_le_card_nsmul _ _ _ fun b hb => hg b i (h3 b hb))
        _ = _ := by rw [h2.card_eq, sum_range_succ]; push_cast; ring
    obtain ⟨S₁, S₂, h1, h2, rfl, h3⟩ := h
    rcases mem_union.1 ha with h4 | h4
    · exact key S₁ S₂ h1 h2 h4 fun b hb => h3 a h4 b hb
    · rw [union_comm]
      exact key S₂ S₁ h2 h1 h4 fun b hb h5 => h3 b hb a h4 h5.symm

/-! ### The trees of a point that remains -/

/-- The causes of the scale `0` are the faulty locations, and there are no others. -/
def faultCause (i : ℕ) (l : Fin T × Slot L) : Set (Finset (Fin T × Slot L)) :=
  {Φ | i = 0 ∧ l ∈ Φ}

open Classical in
/-- The sets of `2 ^ i` locations that can cause a point to remain after `q i` levels. -/
noncomputable def trees (q : ℕ) (V : Finset (Pt₂ L)) : ℕ → Pt₂ L →
    Finset (Finset (Fin T × Slot L))
  | 0, u => (univ.filter fun l : Fin T × Slot L => Nr₂ 2 u (placeOf l)).image fun l => {l}
  | i + 1, u => (V.filter fun v => Nr₂ (4032 * 128 ^ (q * i)) u v ∧
      ¬ Nr₂ (64 * 128 ^ (q * i)) u v).biUnion fun v =>
        (trees q V i u ×ˢ trees q V i v).image fun x => x.1 ∪ x.2

theorem badAt_faultCause_anti (V : Finset (Pt₂ L)) (u : Pt₂ L) :
    Antitone fun j => badAt V (faultCause (T := T)) j u :=
  antitone_nat_of_succ_le fun j Φ h => by
    rcases h with ⟨l, -, h, -⟩ | ⟨v, -, -, h, -⟩
    exacts [absurd h (Nat.succ_ne_zero j), h]

theorem exists_tree_of_badAt {q : ℕ} (hq : 0 < q) (V : Finset (Pt₂ L)) (i : ℕ) (u : Pt₂ L)
    {Φ : Finset (Fin T × Slot L)} (h : Φ ∈ badAt V faultCause (q * i) u) :
    ∃ S ∈ trees q V i u, S ⊆ Φ := by
  classical
  induction i generalizing u with
  | zero =>
    obtain ⟨l, h1, -, h2⟩ := h
    exact ⟨{l}, mem_image.2 ⟨l, mem_filter.2 ⟨mem_univ _, h1⟩, rfl⟩, singleton_subset_iff.2 h2⟩
  | succ i ih =>
    have h1 : Φ ∈ badAt V faultCause (q * i + 1) u :=
      badAt_faultCause_anti V u (by rw [Nat.mul_succ]; omega) h
    rcases h1 with ⟨l, -, h2, -⟩ | ⟨v, hv, h2, h3, h4⟩
    · exact absurd h2 (Nat.succ_ne_zero _)
    · obtain ⟨S₁, hS₁, h5⟩ := ih u h3
      obtain ⟨S₂, hS₂, h6⟩ := ih v h4
      exact ⟨S₁ ∪ S₂, mem_biUnion.2 ⟨v, mem_filter.2 ⟨hv, h2⟩,
        mem_image.2 ⟨(S₁, S₂), mem_product.2 ⟨hS₁, hS₂⟩, rfl⟩⟩, union_subset h5 h6⟩

/-- The radius of the trees. -/
def treeRadius (q : ℕ) : ℕ → ℕ
  | 0 => 2
  | i + 1 => 4032 * 128 ^ (q * i) + treeRadius q i

theorem treeRadius_le {q : ℕ} (hq : 0 < q) (i : ℕ) :
    4 * treeRadius q i ≤ 127 * 128 ^ (q * i) := by
  induction i with
  | zero => simp [treeRadius]
  | succ i ih =>
    have h1 : 128 * 128 ^ (q * i) ≤ 128 ^ (q * (i + 1)) := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by norm_num) (by rw [Nat.mul_succ]; omega)
    unfold treeRadius
    omega

theorem near_of_mem_trees {q : ℕ} (V : Finset (Pt₂ L)) (i : ℕ) (u : Pt₂ L)
    {S : Finset (Fin T × Slot L)} (hS : S ∈ trees q V i u) :
    ∀ l ∈ S, Nr₂ (treeRadius q i) u (placeOf l) := by
  classical
  induction i generalizing u S with
  | zero =>
    obtain ⟨l, h1, rfl⟩ := mem_image.1 hS
    intro l' hl'
    rw [mem_singleton.1 hl']
    exact (mem_filter.1 h1).2
  | succ i ih =>
    obtain ⟨v, hv, h1⟩ := mem_biUnion.1 hS
    obtain ⟨⟨S₁, S₂⟩, h2, rfl⟩ := mem_image.1 h1
    obtain ⟨h3, h4⟩ := mem_product.1 h2
    intro l hl
    rcases mem_union.1 hl with h | h
    · exact (ih u h3 l h).mono (Nat.le_add_left _ _)
    · exact (mem_filter.1 hv).2.1.trans (ih v h4 l h)

theorem isSpread_of_mem_trees {q : ℕ} (hq : 0 < q) (V : Finset (Pt₂ L)) (i : ℕ) (u : Pt₂ L)
    {S : Finset (Fin T × Slot L)} (hS : S ∈ trees q V i u) : IsSpread q i S := by
  classical
  induction i generalizing u S with
  | zero =>
    obtain ⟨l, -, rfl⟩ := mem_image.1 hS
    exact ⟨l, rfl⟩
  | succ i ih =>
    obtain ⟨v, hv, h1⟩ := mem_biUnion.1 hS
    obtain ⟨⟨S₁, S₂⟩, h2, rfl⟩ := mem_image.1 h1
    obtain ⟨h3, h4⟩ := mem_product.1 h2
    refine ⟨S₁, S₂, ih u h3, ih v h4, rfl, fun a ha b hb hab => (mem_filter.1 hv).2.2 ?_⟩
    have h5 := treeRadius_le hq i
    exact (((near_of_mem_trees V i u h3 a ha).trans hab).trans
      (near_of_mem_trees V i v h4 b hb).symm).mono (by omega)

/-- **The number of trees**, with the size of the next level as a reserve. -/
theorem card_trees_le (q : ℕ) (V : Finset (Pt₂ L)) (i : ℕ) (u : Pt₂ L) :
    #(trees (T := T) q V i u) * 2 ^ (39 + 21 * q * (i + 1)) ≤ (2 ^ (54 + 21 * q)) ^ 2 ^ i := by
  classical
  induction i generalizing u with
  | zero =>
    have h1 : #(trees (T := T) q V 0 u) ≤ 2 ^ 15 :=
      card_image_le.trans ((card_near_loc_le u 2).trans (by norm_num))
    calc _ ≤ 2 ^ 15 * 2 ^ (39 + 21 * q * (0 + 1)) := Nat.mul_le_mul_right _ h1
      _ = _ := by rw [← pow_add, pow_zero, pow_one]; congr 1; ring
  | succ i ih =>
    set K := (2 ^ (54 + 21 * q)) ^ 2 ^ i with hK
    set M := 2 ^ (39 + 21 * q * (i + 1)) with hM
    have hV : #(V.filter fun v => Nr₂ (4032 * 128 ^ (q * i)) u v ∧
        ¬ Nr₂ (64 * 128 ^ (q * i)) u v) ≤ 2 ^ (39 + 21 * q * i) := by
      have h1 : 2 * (4032 * 128 ^ (q * i)) + 1 ≤ 2 ^ (13 + 7 * q * i) := by
        have h2 : 128 ^ (q * i) = 2 ^ (7 * q * i) := by
          rw [show (128 : ℕ) = 2 ^ 7 by norm_num, ← pow_mul]; congr 1; ring
        have h3 : 0 < 2 ^ (7 * q * i) := by positivity
        rw [h2, pow_add]; omega
      refine (card_near_point_le h1 V fun v hv => hv.1).trans (le_of_eq ?_)
      congr 1; ring
    have hcard : #(trees (T := T) q V (i + 1) u) * (M * M) ≤ 2 ^ (39 + 21 * q * i) * (K * K) := by
      calc _ ≤ (∑ v ∈ V.filter fun v => Nr₂ (4032 * 128 ^ (q * i)) u v ∧
            ¬ Nr₂ (64 * 128 ^ (q * i)) u v,
              #(trees (T := T) q V i u) * #(trees (T := T) q V i v)) * (M * M) := by
            refine Nat.mul_le_mul_right _ (card_biUnion_le.trans (sum_le_sum fun v _ => ?_))
            exact card_image_le.trans (card_product _ _).le
        _ = ∑ v ∈ V.filter fun v => Nr₂ (4032 * 128 ^ (q * i)) u v ∧
            ¬ Nr₂ (64 * 128 ^ (q * i)) u v,
              #(trees (T := T) q V i u) * M * (#(trees (T := T) q V i v) * M) := by
            rw [sum_mul]; exact sum_congr rfl fun v _ => by ring
        _ ≤ ∑ v ∈ V.filter fun v => Nr₂ (4032 * 128 ^ (q * i)) u v ∧
            ¬ Nr₂ (64 * 128 ^ (q * i)) u v, K * K :=
            sum_le_sum fun v _ => Nat.mul_le_mul (ih u) (ih v)
        _ ≤ _ := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hV
    have hMM : M * M = 2 ^ (39 + 21 * q * i) * 2 ^ (39 + 21 * q * (i + 1 + 1)) := by
      rw [hM, ← pow_add, ← pow_add]; congr 1; ring
    rw [hMM, mul_left_comm] at hcard
    have h1 := Nat.le_of_mul_le_mul_left hcard (by positivity)
    refine h1.trans (le_of_eq ?_)
    rw [hK, ← pow_add]; congr 1; ring

/-! ### The memory -/

open Classical in
/-- **The local memory for noise that is controlled on sparse sets.** The machine is that of
`physical_invariant_memory`. -/
theorem sum_physicalFails_le_of_spread (h2 : 2 ≤ L) {m : ℕ} (hL : 5000 * 128 ^ m ≤ L) {q i : ℕ}
    (hq : 0 < q) (hi : q * i ≤ m + 1) {w : Finset (Fin T × Slot L) → ℝ} (hw0 : ∀ Φ, 0 ≤ w Φ)
    {p : ℝ} (hp : 0 ≤ p) (hw : ∀ S, IsSpread q i S → ∑ Φ with S ⊆ Φ, w Φ ≤ p ^ #S) :
    ∑ Φ with PhysicalFails h2 (planeSweeper m) (2000 * 128 ^ m + 30) Φ, w Φ ≤
      (T + 1) * (L : ℝ) ^ 2 * (2 ^ (54 + 21 * q) * p) ^ 2 ^ i := by
  have h1 : ∀ Φ : Finset (Fin T × Slot L),
      PhysicalFails h2 (planeSweeper m) (2000 * 128 ^ m + 30) Φ →
      ∃ u ∈ spaceTime L T, ∃ S ∈ trees q (spaceTime L T) i u, S ⊆ Φ := by
    intro Φ hΦ
    by_contra hno
    refine restores_of_no_badAt h2 hL (H := faultCause) (x := Φ) (fun l hl => ⟨0, rfl, hl⟩)
      (fun u hu hbad => hno ⟨u, hu, ?_⟩) (fun j hj l h => ?_) hΦ
    · exact exists_tree_of_badAt hq _ i u (badAt_faultCause_anti _ u hi hbad)
    · exact absurd h.1 (by omega)
  have hcard : ∀ u, (#(trees (T := T) q (spaceTime L T) i u) : ℝ) ≤
      (2 ^ (54 + 21 * q)) ^ 2 ^ i := fun u => by
    exact_mod_cast (Nat.le_mul_of_pos_right _ (by positivity)).trans
      (card_trees_le q (spaceTime L T) i u)
  calc _ ≤ ∑ Φ, ∑ u ∈ spaceTime L T, ∑ S ∈ trees q (spaceTime L T) i u,
        if S ⊆ Φ then w Φ else 0 := by
        have h0 : ∀ (S Φ : Finset (Fin T × Slot L)), 0 ≤ if S ⊆ Φ then w Φ else 0 :=
          fun S Φ => by split_ifs; exacts [hw0 Φ, le_rfl]
        rw [sum_filter]
        refine sum_le_sum fun Φ _ => ?_
        split_ifs with h
        · obtain ⟨u, hu, S, hS, hSΦ⟩ := h1 Φ h
          calc w Φ = if S ⊆ Φ then w Φ else 0 := (ite_eq_left hSΦ).symm
            _ ≤ ∑ S ∈ trees q (spaceTime L T) i u, if S ⊆ Φ then w Φ else 0 :=
              single_le_sum (f := fun S => if S ⊆ Φ then w Φ else 0) (fun S _ => h0 S Φ) hS
            _ ≤ _ := single_le_sum (f := fun u => ∑ S ∈ trees q (spaceTime L T) i u,
                if S ⊆ Φ then w Φ else 0) (fun u _ => sum_nonneg fun S _ => h0 S Φ) hu
        · exact sum_nonneg fun u _ => sum_nonneg fun S _ => h0 S Φ
    _ = ∑ u ∈ spaceTime L T, ∑ S ∈ trees q (spaceTime L T) i u, ∑ Φ with S ⊆ Φ, w Φ := by
        rw [sum_comm]
        refine sum_congr rfl fun u _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun S _ => (sum_filter _ _).symm
    _ ≤ ∑ u ∈ spaceTime L T, (2 ^ (54 + 21 * q) * p) ^ 2 ^ i := by
        refine sum_le_sum fun u _ => ?_
        calc _ ≤ ∑ S ∈ trees (T := T) q (spaceTime L T) i u, p ^ 2 ^ i :=
              sum_le_sum fun S hS => by
                have h3 := isSpread_of_mem_trees hq _ i u hS
                rw [← h3.card_eq]; exact hw S h3
          _ ≤ _ := by
              rw [sum_const, nsmul_eq_mul, mul_pow]
              exact mul_le_mul_of_nonneg_right (hcard u) (by positivity)
    _ = _ := by
        rw [sum_const, nsmul_eq_mul, spaceTime, card_product, card_range, card_univ,
          Fintype.card_prod, ZMod.card]
        push_cast; ring

/-! ### Power laws on sparse sets -/

theorem lt_siteDist_of_not_near {a b : Fin T × Slot L} (hab : b.1 = a.1) {ρ : ℕ}
    (h : ¬ Nr₂ ρ (placeOf a) (placeOf b)) : ρ < siteDist a.2 b.2 := by
  by_contra hno
  have h1 := max_le_iff.1 (not_lt.1 hno)
  have h2 : ∀ x y : ZMod L, ringDist x y ≤ ρ → ∃ k : ℤ, |k| ≤ ρ ∧ y = x + (k : ZMod L) :=
    fun x y hxy => ⟨(y - x).valMinAbs, by
      rw [← Int.natCast_natAbs]; exact_mod_cast hxy, by simp⟩
  refine h ⟨?_, ?_, h2 _ _ h1.1, h2 _ _ h1.2⟩ <;> simp only [placeOf, pointAt, hab] <;> omega

/-- **The sum of a power law over a sparse set is bounded**, for every exponent `β` with
`128 ^ (q β) ≥ 4`. -/
theorem IsSpread.sum_powerLaw_le {q i : ℕ} {S : Finset (Fin T × Slot L)} (h : IsSpread q i S)
    {a : Fin T × Slot L} (ha : a ∈ S) {β : ℝ} (hβ : 0 ≤ β)
    (hq : 4 ≤ (128 : ℝ) ^ ((q : ℝ) * β)) :
    ∑ b ∈ S with b.1 = a.1, (1 + (siteDist a.2 b.2 : ℝ)) ^ (-β) ≤ 1 + 2 * 2 ^ β := by
  have h1 := h.sum_erase_le ha
    (g := fun b => if b.1 = a.1 then (1 + (siteDist a.2 b.2 : ℝ)) ^ (-β) else 0)
    (G := fun k => 2 ^ β * (1 / 4) ^ k) (fun b => by split_ifs <;> positivity) fun b k hb => by
      split_ifs with hab
      · have h2 := lt_siteDist_of_not_near hab hb
        have h3 : (128 : ℝ) ^ (q * k) / 2 ≤ 1 + (siteDist a.2 b.2 : ℝ) := by
          have h4 : 128 ^ (q * k) ≤ 2 * (1 + siteDist a.2 b.2) := by omega
          have h5 : ((128 ^ (q * k) : ℕ) : ℝ) ≤ ((2 * (1 + siteDist a.2 b.2) : ℕ) : ℝ) := by
            exact_mod_cast h4
          push_cast at h5; linarith
        calc _ ≤ ((128 : ℝ) ^ (q * k) / 2) ^ (-β) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) h3 (by linarith)
          _ = 2 ^ β * (((128 : ℝ) ^ ((q : ℝ) * β)) ^ k)⁻¹ := by
              rw [Real.div_rpow (by positivity) (by norm_num),
                Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) β, div_inv_eq_mul,
                mul_comm, Real.rpow_neg (by positivity), ← Real.rpow_natCast,
                ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
              congr 3; push_cast; ring
          _ ≤ _ := by
              rw [one_div, inv_pow]
              gcongr
      · positivity
  rw [sum_filter, ← add_sum_erase S _ ha]
  refine add_le_add ?_ (h1.trans ?_)
  · rw [ite_eq_left rfl]
    have h2 : (0 : ℝ) ≤ siteDist a.2 a.2 := Nat.cast_nonneg _
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  · have h2 : ∑ k ∈ range i, (2 : ℝ) ^ k * (2 ^ β * (1 / 4) ^ k) =
        2 ^ β * ∑ k ∈ range i, (1 / 2 : ℝ) ^ k := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [show (1 / 2 : ℝ) = 2 * (1 / 4) by norm_num, mul_pow]; ring
    have h3 : ∑ k ∈ range i, (1 / 2 : ℝ) ^ k ≤ 2 := by
      rw [geom_sum_eq (by norm_num)]
      have h4 : (0 : ℝ) ≤ (1 / 2) ^ i := by positivity
      rw [show ((1 / 2 : ℝ) ^ i - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2) ^ i by ring]
      linarith
    rw [h2, mul_comm 2]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)

theorem siteDist_triangle (a b c : Slot L) :
    siteDist a b ≤ siteDist a c + siteDist b c := by
  have h1 : ∀ x y z : ZMod L, ringDist x y ≤ ringDist x z + ringDist y z := fun x y z =>
    ringDist_le ⟨(z - x).valMinAbs - (z - y).valMinAbs, by
      refine (abs_sub _ _).trans (le_of_eq ?_)
      unfold ringDist; push_cast; rfl,
      by push_cast [ZMod.coe_valMinAbs]; ring⟩
  unfold siteDist
  have h2 := h1 (siteAt a.anchor 0) (siteAt b.anchor 0) (siteAt c.anchor 0)
  have h3 := h1 (siteAt a.anchor 1) (siteAt b.anchor 1) (siteAt c.anchor 1)
  omega

/-- **The square of a power law** with the exponent `α > 1` decays with the exponent `α - 1`. -/
theorem sum_powerLaw_mul_le {α : ℝ} (hα : 1 < α) (a b : Slot L) :
    ∑ c, (1 + (siteDist a c : ℝ)) ^ (-α) * (1 + (siteDist b c : ℝ)) ^ (-α) ≤
      256 * shellSum (α + 1) * 2 ^ α * (1 + (siteDist a b : ℝ)) ^ (-(α - 1)) := by
  -- the larger distance is at least half of the distance of `a` and `b`
  have key : ∀ u v D : ℝ, 0 < v → v ≤ u → 0 < D → D ≤ 2 * u →
      u ^ (-α) * v ^ (-α) ≤ 2 ^ (α - 1) * D ^ (-(α - 1)) * v ^ (-(α + 1)) := by
    intro u v D hv hvu hD hDu
    have hu : 0 < u := hv.trans_le hvu
    calc u ^ (-α) * v ^ (-α) = u ^ (-(α - 1)) * (u ^ (-1 : ℝ) * v ^ (-α)) := by
          rw [← mul_assoc, ← Real.rpow_add hu]; congr 2; ring
      _ ≤ (D / 2) ^ (-(α - 1)) * (v ^ (-1 : ℝ) * v ^ (-α)) := by
          refine mul_le_mul (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith)
            (by linarith)) (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hv hvu
              (by norm_num)) (by positivity)) (by positivity) (by positivity)
      _ = _ := by
          rw [← Real.rpow_add hv, Real.div_rpow hD.le (by norm_num),
            Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm (D ^ _)]
          congr 2; ring
  set D : ℝ := 1 + (siteDist a b : ℝ) with hD
  have hD0 : 0 < D := by positivity
  calc _ ≤ ∑ c, 2 ^ (α - 1) * D ^ (-(α - 1)) * ((1 + (siteDist a c : ℝ)) ^ (-(α + 1)) +
        (1 + (siteDist b c : ℝ)) ^ (-(α + 1))) := by
        refine sum_le_sum fun c _ => ?_
        have h1 : (siteDist a b : ℝ) ≤ siteDist a c + siteDist b c := by
          exact_mod_cast siteDist_triangle a b c
        have h2 : (0 : ℝ) ≤ (1 + (siteDist a c : ℝ)) ^ (-(α + 1)) := by positivity
        have h3 : (0 : ℝ) ≤ (1 + (siteDist b c : ℝ)) ^ (-(α + 1)) := by positivity
        have h4 : (0 : ℝ) ≤ 2 ^ (α - 1) * D ^ (-(α - 1)) := by positivity
        rcases le_total (siteDist a c : ℝ) (siteDist b c) with h | h
        · rw [mul_comm]
          refine (key _ _ D (by positivity) (by linarith) hD0 (by rw [hD]; linarith)).trans ?_
          exact mul_le_mul_of_nonneg_left (by linarith) h4
        · refine (key _ _ D (by positivity) (by linarith) hD0 (by rw [hD]; linarith)).trans ?_
          exact mul_le_mul_of_nonneg_left (by linarith) h4
    _ ≤ 2 ^ (α - 1) * D ^ (-(α - 1)) * (256 * shellSum (α + 1) + 256 * shellSum (α + 1)) := by
        rw [← mul_sum, sum_add_distrib]
        exact mul_le_mul_of_nonneg_left (add_le_add (Circuit.sum_powerLaw_le (by linarith) a)
          (Circuit.sum_powerLaw_le (by linarith) b)) (by positivity)
    _ = _ := by
        have : (2 : ℝ) ^ α = 2 * 2 ^ (α - 1) := by
          rw [Real.rpow_sub_one (by norm_num)]; ring
        rw [this]; ring

end LocalDecoder.Sweep.Circuit
