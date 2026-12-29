/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.LDPC.GallagerExpansion
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Seven permutations which expand at every scale

On any finite set there are seven permutations such that, for every subset `S`, the union
of the images reaches either `|S|` new points or at least half the complement. This holds
also for the inverse permutations. The constant and the treatment of small widths matter
for the parallel verification of cat states.

For `k = |S|`, first exclude an external boundary of size `m < k` with `2 k + m ≤ n`.
The union bound costs `C(n-k,m) C(k+m,k)^7 / C(n,k)^6`. Its maximum at fixed `k` is
at `n = 3k-1, m = k-1`, and these maxima decrease at least geometrically. A cut larger
than one third is handled by looking back from the unreached points.
-/

open Finset Equiv Nat

namespace PermutationExpansion

/-! ## A finite first-moment estimate -/

private def B (k r : ℕ) : ℚ := ((k + r).choose k : ℚ)

private theorem B_pos (k r : ℕ) : 0 < B k r :=
  Nat.cast_pos.mpr (choose_pos (by omega))

private theorem B_swap (k r : ℕ) : B k r = B r k := by
  unfold B
  rw [Nat.add_comm r k, Nat.choose_symm_add]

private theorem B_succ (k r : ℕ) :
    B k (r + 1) = B k r * (k + (r : ℚ) + 1) / (r + 1) := by
  apply (eq_div_iff (by positivity : (r : ℚ) + 1 ≠ 0)).mpr
  have h := choose_mul_succ_eq (k + r) k
  rw [show k + r + 1 - k = r + 1 by omega, add_assoc k r 1] at h
  unfold B
  exact_mod_cast h.symm

private theorem B_first (k r : ℕ) :
    B (k + 1) r = B k r * (k + (r : ℚ) + 1) / (k + 1) := by
  rw [B_swap, B_succ, B_swap r, add_comm (r : ℚ)]

private theorem B_mono (k : ℕ) : Monotone (B k) := by
  intro i j h
  exact Nat.cast_le.mpr (choose_le_choose k (Nat.add_le_add_left h k))

/-- At fixed `k,m`, extra points can only decrease the union bound. -/
private theorem extra (k m : ℕ) (hm : m ≤ k) (t : ℕ) :
    B m (k + t) / B k (k + m + t) ^ 6 ≤ B m k / B k (k + m) ^ 6 := by
  induction t with
  | zero => simp
  | succ t ih =>
    refine le_trans ?_ ih
    rw [← Nat.add_assoc k t, ← Nat.add_assoc (k + m) t, B_succ m, B_succ k]
    push_cast
    let x : ℚ := k + (t : ℚ) + 1
    let y : ℚ := k + (m : ℚ) + t + 1
    have hx : 0 < x := by unfold x; positivity
    have hy : 0 < y := by unfold y; positivity
    have hmk : (m : ℚ) ≤ k := by exact_mod_cast hm
    have h1 : (m : ℚ) / x ≤ 2 * (k / y) := by
      rw [← mul_div_assoc, div_le_div_iff₀ hx hy]
      exact (mul_le_mul_of_nonneg_right hmk hy.le).trans (by
        unfold x y
        nlinarith [mul_le_mul_of_nonneg_left hmk (Nat.cast_nonneg (α := ℚ) k)])
    have hz : 0 ≤ (k : ℚ) / y := by positivity
    have h2 : ((m : ℚ) + (k + (t : ℚ)) + 1) / (k + (t : ℚ) + 1) ≤
        (((k : ℚ) + (k + (m : ℚ) + t) + 1) / (k + (m : ℚ) + t + 1)) ^ 6 := by
      change ((m : ℚ) + _ + 1) / x ≤ (((k : ℚ) + _ + 1) / y) ^ 6
      rw [show (m : ℚ) + (k + (t : ℚ)) + 1 = x + m by unfold x; ring,
        show (k : ℚ) + (k + (m : ℚ) + t) + 1 = y + k by unfold y; ring,
        add_div x, add_div y, div_self hx.ne', div_self hy.ne']
      linarith [one_add_mul_le_pow (show (-2 : ℚ) ≤ (k : ℚ) / y by linarith) 6]
    rw [mul_div_assoc, mul_div_assoc (B k _), mul_pow, div_mul_eq_div_div]
    have := B_pos m (k + t)
    exact div_le_of_le_mul₀ (by positivity) (by positivity)
      (by rw [mul_div_right_comm]; gcongr)

private theorem ratio_mono (k : ℕ) :
    Monotone (fun r => B k r / B k (k + r)) := by
  refine monotone_nat_of_le_succ fun r => ?_
  rw [← Nat.add_assoc, B_succ k r, B_succ k (k + r)]
  push_cast
  have hp := B_pos k r
  have hq := B_pos k (k + r)
  field_simp
  nlinarith

private def a (s : ℕ) := B (s + 1) s
private def d (s : ℕ) := B (s + 1) (s + 1 + s)

private theorem a_succ (s : ℕ) :
    a (s + 1) = a s * (2 * (2 * (s : ℚ) + 3)) / (s + 2) := by
  unfold a
  rw [B_first (s + 1), B_succ (s + 1)]
  push_cast
  field_simp
  ring

private theorem d_succ (s : ℕ) :
    d (s + 1) = d s * (3 * (3 * (s : ℚ) + 4) * (3 * s + 5)) /
      (2 * (s + 2) * (2 * s + 3)) := by
  unfold d
  rw [show s + 1 + 1 + (s + 1) = s + 1 + s + 1 + 1 by omega, B_first (s + 1),
    B_succ (s + 1) (s + 1 + s + 1), B_succ (s + 1) (s + 1 + s)]
  push_cast
  field_simp
  ring

private theorem diagonal (s : ℕ) :
    a s ^ 2 * (a s / d s) ^ 6 ≤ (3 / 4 : ℚ) ^ s / 64 := by
  induction s with
  | zero => norm_num [a, d, B, Nat.choose]
  | succ s ih =>
    have ha : 0 < a s := B_pos _ _
    have hd : 0 < d s := B_pos _ _
    have h1 : a (s + 1) ≤ 4 * a s := by
      rw [a_succ, div_le_iff₀ (by positivity)]
      linarith
    have h2 : a (s + 1) / d (s + 1) ≤ (3 / 5) * (a s / d s) := by
      rw [a_succ, d_succ]
      field_simp
      nlinarith [Nat.cast_nonneg (α := ℚ) s]
    have ha' : 0 < a (s + 1) := B_pos _ _
    have hd' : 0 < d (s + 1) := B_pos _ _
    calc
      _ ≤ (4 * a s) ^ 2 * (3 / 5 * (a s / d s)) ^ 6 := by gcongr
      _ = (4 ^ 2 * (3 / 5) ^ 6) * (a s ^ 2 * (a s / d s) ^ 6) := by ring
      _ ≤ (3 / 4) * ((3 / 4) ^ s / 64) :=
        mul_le_mul (by norm_num) ih (by positivity) (by norm_num)
      _ = _ := by ring

private theorem moment (n s m : ℕ) (hm : m ≤ s) (hn : 2 * (s + 1) + m ≤ n) :
    ((n - (s + 1)).choose m : ℚ) * ((s + 1 + m).choose (s + 1) : ℚ) ^ 7 /
      (n.choose (s + 1) : ℚ) ^ 6 ≤ (3 / 4 : ℚ) ^ s / 64 := by
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hn
  let k := s + 1
  have hr := ratio_mono k hm
  have he := extra k m (by omega) t
  have hm' := B_mono k hm
  have hp := B_pos k m
  have hq := B_pos k (k + m)
  rw [B_swap m k] at he
  calc
    _ = (B m (k + t) / B k (k + m + t) ^ 6) * B k m ^ 7 := by
      rw [div_mul_eq_mul_div]
      unfold B k
      rw [show n - (s + 1) = m + (s + 1 + t) by omega,
        show n = s + 1 + (s + 1 + m + t) by omega]
    _ ≤ (B k m / B k (k + m) ^ 6) * B k m ^ 7 := by gcongr
    _ = B k m ^ 2 * (B k m / B k (k + m)) ^ 6 := by rw [div_pow]; ring
    _ ≤ B k s ^ 2 * (B k s / B k (k + s)) ^ 6 := by gcongr
    _ ≤ _ := diagonal s

/-! ## Counting bad cuts -/

variable {α : Type*} [DecidableEq α]

/-- The points of `S` together with all their destinations. -/
def reach {r : ℕ} (p : Fin r → Perm α) (S : Finset α) : Finset α :=
  S ∪ univ.biUnion fun i => S.map (p i).toEmbedding

theorem subset_reach {r : ℕ} (p : Fin r → Perm α) (S : Finset α) : S ⊆ reach p S :=
  subset_union_left

theorem mem_reach {r : ℕ} {p : Fin r → Perm α} {S : Finset α} {x : α} :
    x ∈ reach p S ↔ x ∈ S ∨ ∃ i, (p i).symm x ∈ S := by
  simp [reach]

variable [Fintype α]

/-- At least `|S|` new points, or at least half of the points outside `S`. -/
def Expands {r : ℕ} (p : Fin r → Perm α) : Prop :=
  ∀ S, 2 * #S ≤ #(reach p S) ∨ Fintype.card α + #S ≤ 2 * #(reach p S)

instance {r : ℕ} (p : Fin r → Perm α) : Decidable (Expands p) := by
  unfold Expands
  infer_instance

private def trapped (S T : Finset α) : Finset (Fin 7 → Perm α) :=
  Fintype.piFinset fun _ => univ.filter fun τ : Perm α => S.map τ.toEmbedding ⊆ S ∪ T

private def covers (S : Finset α) (m : ℕ) :=
  (powersetCard m Sᶜ).biUnion (trapped S)

private def bad (α : Type*) [Fintype α] [DecidableEq α] (s : ℕ) : Finset (Fin 7 → Perm α) :=
  if 2 * (s + 1) ≤ Fintype.card α then
    (powersetCard (s + 1) univ).biUnion fun S => covers S (min s (Fintype.card α - 2 * (s + 1)))
  else ∅

private theorem trapped_count (S T : Finset α) (h : T ⊆ Sᶜ) :
    #(trapped S T) * (Fintype.card α).choose #S ^ 7 =
      (#S + #T).choose #S ^ 7 * Fintype.card (Fin 7 → Perm α) := by
  have hd : Disjoint S T := disjoint_left.mpr fun _ hx hy => mem_compl.mp (h hy) hx
  have hq := Gallager.card_map_subset_mul_choose S (S ∪ T)
  rw [card_union_of_disjoint hd] at hq
  simp only [trapped, Fintype.card_piFinset, prod_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_fun, Fintype.card_perm, ← mul_pow, hq]

private theorem bad_count (s : ℕ) :
    (#(bad α s) : ℚ) ≤ ((3 / 4 : ℚ) ^ s / 64) * Fintype.card (Fin 7 → Perm α) := by
  let n := Fintype.card α
  let m := min s (n - 2 * (s + 1))
  let N := Fintype.card (Fin 7 → Perm α)
  unfold bad
  split_ifs with hs
  · change 2 * (s + 1) ≤ n at hs
    have hb : 0 < n.choose (s + 1) := choose_pos (by omega)
    have ht : ∀ S ∈ powersetCard (s + 1) (univ : Finset α),
        #(covers S m) * n.choose (s + 1) ^ 7 ≤
        (n - (s + 1)).choose m * ((s + 1 + m).choose (s + 1) ^ 7 * N) := by
      intro S hS
      have h := (mem_powersetCard.mp hS).2
      refine (Nat.mul_le_mul_right _ (card_biUnion_le (t := trapped S))).trans ?_
      rw [sum_mul]
      refine (sum_le_sum (g := fun _ => (s + 1 + m).choose (s + 1) ^ 7 * N)
        fun T hT => ?_).trans (le_of_eq ?_)
      · obtain ⟨hT, ht⟩ := mem_powersetCard.mp hT
        simpa only [h, ht] using (trapped_count S T hT).le
      · rw [sum_const, card_powersetCard, card_compl, h, smul_eq_mul]
    have htotal : #((powersetCard (s + 1) (univ : Finset α)).biUnion fun S => covers S m) *
        n.choose (s + 1) ^ 7 ≤ n.choose (s + 1) *
        ((n - (s + 1)).choose m * ((s + 1 + m).choose (s + 1) ^ 7 * N)) := by
      refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
      rw [sum_mul]
      refine (sum_le_sum ht).trans (le_of_eq ?_)
      rw [sum_const, card_powersetCard, Finset.card_univ, smul_eq_mul]
    rw [pow_succ, ← mul_assoc, mul_comm (n.choose (s + 1))] at htotal
    have hcancel := Nat.le_of_mul_le_mul_right htotal hb
    have hmoment := moment n s m (min_le_left _ _) (by unfold m; omega)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hmoment (Nat.cast_nonneg N))
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact_mod_cast (show _ from (by rw [mul_assoc]; exact hcancel :
      #((powersetCard (s + 1) (univ : Finset α)).biUnion fun S => covers S m) *
        n.choose (s + 1) ^ 6 ≤
      (n - (s + 1)).choose m * (s + 1 + m).choose (s + 1) ^ 7 * N))
  · simp only [card_empty, Nat.cast_zero]
    positivity

private def badCuts (α : Type*) [Fintype α] [DecidableEq α] :=
  (range (Fintype.card α)).biUnion (bad α)

private theorem card_badCuts :
    16 * #(badCuts α) ≤ Fintype.card (Fin 7 → Perm α) := by
  let n := Fintype.card α
  let N := Fintype.card (Fin 7 → Perm α)
  have hg : ∑ i ∈ range n, (3 / 4 : ℚ) ^ i ≤ 4 := by
    linarith [geom_sum_mul (3 / 4 : ℚ) n, pow_nonneg (show (0 : ℚ) ≤ 3 / 4 by norm_num) n]
  have h : (#(badCuts α) : ℚ) ≤ (N : ℚ) / 16 := by
    calc
      _ ≤ ∑ i ∈ range n, (#(bad α i) : ℚ) := by
        rw [← Nat.cast_sum]
        exact Nat.cast_le.mpr card_biUnion_le
      _ ≤ ∑ i ∈ range n, (3 / 4 : ℚ) ^ i / 64 * N := sum_le_sum fun i _ => bad_count i
      _ = (∑ i ∈ range n, (3 / 4 : ℚ) ^ i) / 64 * N := by
        simp only [div_eq_mul_inv, ← sum_mul]
      _ ≤ 4 / 64 * (N : ℚ) := by gcongr
      _ = _ := by ring
  rw [le_div_iff₀ (by norm_num), mul_comm] at h
  exact_mod_cast h

private theorem small {p : Fin 7 → Perm α} (h : p ∉ badCuts α) (S : Finset α) :
    2 * #S ≤ #(reach p S) ∨ Fintype.card α < #S + #(reach p S) := by
  have hlo := card_le_card (subset_reach p S)
  by_contra! hc
  obtain ⟨s, hs⟩ : ∃ s : ℕ, #S = s + 1 := ⟨#S - 1, by omega⟩
  let m := min s (Fintype.card α - 2 * (s + 1))
  let E := reach p S \ S
  have he : #E ≤ m := by
    rw [show #E = #(reach p S) - #S from card_sdiff_of_subset (subset_reach p S)]
    unfold m
    omega
  obtain ⟨T, hT, ht, hcard⟩ := exists_subsuperset_card_eq
    (show E ⊆ Sᶜ from fun _ hx => mem_compl.mpr (mem_sdiff.mp hx).2) he
    (by rw [card_compl]; unfold m; omega)
  apply h
  refine mem_biUnion.mpr ⟨s, mem_range.mpr (by omega), ?_⟩
  rw [bad, ite_eq_left (by omega)]
  refine mem_biUnion.mpr ⟨S, mem_powersetCard.mpr ⟨subset_univ _, hs⟩, ?_⟩
  refine mem_biUnion.mpr ⟨T, mem_powersetCard.mpr ⟨ht, hcard⟩, Fintype.mem_piFinset.mpr ?_⟩
  intro i
  refine mem_filter.mpr ⟨mem_univ _, fun x hx => ?_⟩
  by_cases hxS : x ∈ S
  · exact mem_union_left _ hxS
  · exact mem_union_right _ (hT (mem_sdiff.mpr
      ⟨mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ _, hx⟩), hxS⟩))

private theorem expands_of_good {p : Fin 7 → Perm α}
    (h : p ∉ badCuts α) (hi : p⁻¹ ∉ badCuts α) : Expands p := by
  intro S
  have hsub : reach p⁻¹ (reach p S)ᶜ ⊆ Sᶜ := by
    intro x hx
    apply mem_compl.mpr
    intro hxS
    rcases mem_reach.mp hx with hx | ⟨i, hx⟩
    · exact mem_compl.mp hx (subset_reach p S hxS)
    · apply mem_compl.mp hx
      exact mem_reach.mpr (.inr ⟨i, by
        change (p i).symm (p i x) ∈ S
        simpa⟩)
  have ha := card_le_card hsub
  have hb := small hi (reach p S)ᶜ
  rw [card_compl S] at ha
  rw [card_compl (reach p S)] at hb
  have hc := small h S
  have hd := card_le_univ S
  have he := card_le_univ (reach p S)
  omega

/-- **All widths, no asymptotics.** At least seven eighths of seven-tuples have the
stated expansion in both directions. Repetitions and fixed points are allowed. -/
theorem seven_good_count (α : Type*) [Fintype α] [DecidableEq α] :
    7 * Fintype.card (Fin 7 → Perm α) ≤
      8 * #{p : Fin 7 → Perm α | Expands p ∧ Expands p⁻¹} := by
  classical
  let lost := badCuts α ∪ (badCuts α).map (Equiv.inv _).toEmbedding
  have hsub : lostᶜ ⊆ univ.filter (fun p : Fin 7 → Perm α => Expands p ∧ Expands p⁻¹) := by
    intro p hp
    have hn := mem_compl.mp hp
    have h1 : p ∉ badCuts α := fun h => hn (mem_union_left _ h)
    have h2 : p⁻¹ ∉ badCuts α := fun h => hn (mem_union_right _
      (mem_map.mpr ⟨p⁻¹, h, inv_inv _⟩))
    exact mem_filter.mpr ⟨mem_univ _, expands_of_good h1 h2, expands_of_good h2 (by simpa)⟩
  have h := card_le_card hsub
  rw [card_compl] at h
  have hl : #lost ≤ #(badCuts α) + #(badCuts α) := by
    simpa only [card_map] using card_union_le (badCuts α)
      ((badCuts α).map (Equiv.inv _).toEmbedding)
  have := card_badCuts (α := α)
  omega

/-- A choice of seven matchings for every finite type. -/
theorem exists_seven (α : Type*) [Fintype α] [DecidableEq α] :
    ∃ p : Fin 7 → Perm α, Expands p ∧ Expands p⁻¹ := by
  classical
  have h := seven_good_count α
  have hN : 0 < Fintype.card (Fin 7 → Perm α) := Fintype.card_pos
  obtain ⟨p, hp⟩ := card_pos.mp (show 0 < #{p : Fin 7 → Perm α | Expands p ∧ Expands p⁻¹}
    by omega)
  exact ⟨p, (mem_filter.mp hp).2⟩

end PermutationExpansion
