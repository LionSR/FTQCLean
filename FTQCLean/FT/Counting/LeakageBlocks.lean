/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.LeakageBlockDefs
import FTQCLean.FT.Counting.MechanismCompression
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A toric memory threshold inverse-linear in the leakage lifetime

Strengthening of the leakage theorem in `docs/new-results/leakage-surface.tex`.
Push the original joint local-stochastic law forward to start blocks. The rate
cost is linear in the lifetime, the degree is at most 74 and the distance is at
least `⌈L/2⌉`. This works for adversarial labels, even with overlapping leaks.
-/

open Finset

namespace Toric.Extraction.Leakage

variable {L T ℓ : ℕ}

/-- Start round of an individual fault mechanism. -/
def start : Mech L T → Fin T
  | .inl i => i.val.1
  | .inr (_, t) => t

theorem footprint_time (hℓ : 1 ≤ ℓ) (x : Mech L T) (i : ChargedLocation L T)
    (hi : i ∈ footprint ℓ x) : (start x).val ≤ i.val.1.val ∧
      i.val.1.val < (start x).val + ℓ := by
  rcases x with k | ⟨w,t⟩
  · obtain rfl : i = k := mem_singleton.mp hi
    exact ⟨le_rfl, Nat.lt_add_of_pos_right hℓ⟩
  · exact ⟨(mem_filter.mp hi).2.1, (mem_filter.mp hi).2.2.1⟩

/-- Unique block charged for each actual mechanism. -/
def blockOf (hℓ : 1 ≤ ℓ) (x : Mech L T) : Block L T ℓ :=
  (mechSite x, ⟨(start x).val / ℓ, by
    have h := Nat.div_mul_le_self (start x).val ℓ
    rw [← Nat.succ_le_iff, Nat.le_div_iff_mul_le hℓ, Nat.succ_mul]
    omega⟩)

theorem block_interval (hℓ : 1 ≤ ℓ) (x : Mech L T) {b : Block L T ℓ}
    (hb : blockOf hℓ x = b) :
    (start x).val ∈ Ico (b.2.val * ℓ) ((b.2.val + 1) * ℓ) := by
  subst b
  exact mem_Ico.mpr ⟨Nat.div_mul_le_self _ _, (Nat.div_lt_iff_lt_mul hℓ).mp (by simp [blockOf])⟩

theorem mem_blockFootprint {i : ChargedLocation L T} {b : Block L T ℓ} :
    i ∈ blockFootprint ℓ b ↔ b.2.val * ℓ ≤ i.val.1.val ∧
      i.val.1.val + 1 < (b.2.val + 2) * ℓ ∧ AtSite b.1 i.val.2 := by
  classical
  simp only [blockFootprint, mem_filter, mem_univ, true_and]

theorem footprint_subset_block (hℓ : 1 ≤ ℓ) (x : Mech L T) :
    footprint ℓ x ⊆ blockFootprint ℓ (blockOf hℓ x) := by
  intro i hi
  obtain ⟨ht,hu⟩ := mem_Ico.mp (block_interval hℓ x rfl)
  obtain ⟨ha,hb⟩ := footprint_time hℓ x i hi
  refine mem_blockFootprint.mpr ⟨ht.trans ha, ?_, footprint_atSite ℓ x i hi⟩
  rw [add_mul, one_mul] at hu
  rw [add_mul, two_mul]
  omega

/-! ### Bounding the degree in spacetime -/

private def withinTwo (i : Fin L) : Finset (Fin L) :=
  [i, finRotate L i, (finRotate L).symm i, finRotate L (finRotate L i),
    (finRotate L).symm ((finRotate L).symm i)].toFinset

private theorem withinTwo_of_near {i j k : Fin L} (h : Near i k) (h' : Near j k) :
    j ∈ withinTwo i := by
  rcases h' with rfl | h' | h'
  · rcases h with rfl | rfl | rfl <;> simp [withinTwo]
  · rw [← (finRotate L).symm_apply_eq.mpr h']
    rcases h with rfl | rfl | rfl <;>
      simp [withinTwo, -finRotate_apply, -finRotate_symm_apply]
  · rw [← (finRotate L).eq_symm_apply.mp h']
    rcases h with rfl | rfl | rfl <;>
      simp [withinTwo, -finRotate_apply, -finRotate_symm_apply]

private def nearby (u : Site L) := withinTwo u.1 ×ˢ withinTwo u.2

private theorem nearby_card (u : Site L) : (nearby u).card ≤ 25 := by
  have h (i : Fin L) : (withinTwo i).card ≤ 5 := List.toFinset_card_le _
  rw [nearby, card_product]
  exact Nat.mul_le_mul (h _) (h _)

private theorem overlap_locality (hL : 2 ≤ L) {u v : Site L} {i j : ChargedLocation L T}
    (hi : AtSite u i.val.2) (hj : AtSite v j.val.2)
    (h : i = j ∨ (detectorOverlap hL T).Adj i j) :
    v ∈ nearby u ∧ i.val.1.val ≤ j.val.1.val + 1 ∧ j.val.1.val ≤ i.val.1.val + 1 := by
  have space {z : Site L} (hu : Box u z) (hv : Box v z) : v ∈ nearby u :=
    mem_product.mpr ⟨withinTwo_of_near hu.1 hv.1, withinTwo_of_near hu.2 hv.2⟩
  rcases h with rfl | ⟨-, f, g, k, a, hf, hg, h₁, h₂⟩
  · exact ⟨space hi.anchor_box hj.anchor_box, by omega, by omega⟩
  have ht := (detectorColumn_locality hL _ _ _ _ h₁).1
  have ht' := (detectorColumn_locality hL _ _ _ _ h₂).1
  exact ⟨space (detector_box hL (hf.symm ▸ hi) h₁) (detector_box hL (hg.symm ▸ hj) h₂),
    by omega, by omega⟩

/-- At most 25 possible spatial centres and three possible time bins,
including the block itself. No dependence on lifetime or torus size. -/
theorem block_degree_le (hL : 2 ≤ L) (b : Block L T ℓ) :
    ((Mechanism.graph (detectorOverlap hL T) (blockFootprint ℓ)).neighborFinset b).card ≤
      74 := by
  classical
  let G := Mechanism.graph (detectorOverlap hL T) (blockFootprint (L := L) (T := T) ℓ)
  let times := Icc (b.2.val - 1) (b.2.val + 1)
  let idx (c : Block L T ℓ) := (c.1, c.2.val)
  have hinj : Function.Injective idx :=
    fun _ _ he => Prod.ext (Prod.mk.inj he).1 (Fin.ext (Prod.mk.inj he).2)
  have hmap : ∀ c ∈ insert b (G.neighborFinset b), idx c ∈ nearby b.1 ×ˢ times := by
    intro c hc
    rcases mem_insert.mp hc with rfl | hc
    · simp [idx, nearby, withinTwo, times]
    obtain ⟨-, i, hi, j, hj, h⟩ := (SimpleGraph.mem_neighborFinset _ _ _).mp hc
    obtain ⟨hbi, hib, hi'⟩ := mem_blockFootprint.mp hi
    obtain ⟨hcj, hjc, hj'⟩ := mem_blockFootprint.mp hj
    obtain ⟨space, ht, ht'⟩ := overlap_locality hL hi' hj' h
    refine mem_product.mpr ⟨space, mem_Icc.mpr ?_⟩
    have hbc : b.2.val < c.2.val + 2 :=
      Nat.lt_of_mul_lt_mul_right ((hbi.trans ht).trans_lt hjc)
    have hcb : c.2.val < b.2.val + 2 :=
      Nat.lt_of_mul_lt_mul_right ((hcj.trans ht').trans_lt hib)
    change b.2.val - 1 ≤ c.2.val ∧ c.2.val ≤ b.2.val + 1
    omega
  have htimes : times.card ≤ 3 := by simp only [times, Nat.card_Icc]; omega
  have bound : (insert b (G.neighborFinset b)).card ≤ 25 * 3 := by
    refine (card_le_card_of_injOn idx hmap hinj.injOn).trans ?_
    rw [card_product]
    exact Nat.mul_le_mul (nearby_card _) htimes
  rw [card_insert_of_notMem (by simp)] at bound
  change (G.neighborFinset b).card ≤ 74
  omega

/-! ### Cost of pushing the noise forward -/

private def slots (u : Site L) : Finset (Slot L) :=
  [Slot.prep (.inl (.inl u)), .prep (.inl (.inr u)), .prep (.inr (.inl u)),
    .prep (.inr (.inr u)), .cnot .east (.inl u), .cnot .east (.inr u),
    .cnot .north (.inl u), .cnot .north (.inr u), .cnot .south (.inl u),
    .cnot .south (.inr u), .cnot .west (.inl u), .cnot .west (.inr u),
    .read (.inl u), .read (.inr u), .readIdle (.inl u), .readIdle (.inr u)].toFinset

private def lastSlots (u : Site L) : Finset (Slot L) :=
  {.finalIdle (.inl u), .finalIdle (.inr u)}

private theorem slot_cases (i : ChargedLocation L T) :
    let u := coord i.val.2.anchor
    i.val.2 ∈ slots u ∨ (i.val.1.val = T - 1 ∧ i.val.2 ∈ lastSlots u) := by
  rcases i with ⟨⟨t,s⟩,h⟩
  cases s with
  | prep w => rcases w with (u | u) | (u | u) <;> left <;> simp [slots, coord, Slot.anchor]
  | cnot d a => cases d <;> cases a <;> left <;> simp [slots, coord, Slot.anchor]
  | read a => cases a <;> left <;> simp [slots, coord, Slot.anchor]
  | readIdle e => cases e <;> left <;> simp [slots, coord, Slot.anchor]
  | finalIdle e =>
    change t.val + 1 = T at h
    right
    exact ⟨by dsimp; omega, by cases e <;> simp [lastSlots, coord, Slot.anchor]⟩

private def wires (u : Site L) : Finset (Wire L) :=
  [Sum.inl (.inl u), .inl (.inr u), .inr (.inl u), .inr (.inr u)].toFinset

private theorem mem_wires (w : Wire L) : w ∈ wires (coord w) := by
  rcases w with (v | v) | (v | v) <;> simp [wires, coord]

/-- Count actual locations by anchor in a set of rounds. The extra idle
layer is charged at most once, even for long intervals. -/
theorem location_card_le (u : Site L) (times : Finset ℕ) :
    (univ.filter fun i : ChargedLocation L T =>
      coord i.val.2.anchor = u ∧ i.val.1.val ∈ times).card ≤ 16 * times.card + 2 := by
  let idx (i : ChargedLocation L T) := (i.val.1.val, i.val.2)
  let C := times ×ˢ slots u ∪ ({T - 1} ×ˢ lastSlots u)
  have hinj : Function.Injective idx := fun _ _ e =>
    Subtype.ext (Prod.ext (Fin.ext (Prod.mk.inj e).1) (Prod.mk.inj e).2)
  have map : ∀ i ∈ univ.filter (fun i : ChargedLocation L T =>
      coord i.val.2.anchor = u ∧ i.val.1.val ∈ times), idx i ∈ C := by
    intro i hi
    obtain ⟨rfl, ht⟩ := (mem_filter.mp hi).2
    rcases slot_cases i with h | ⟨h,hl⟩
    · exact mem_union_left _ (mem_product.mpr ⟨ht, h⟩)
    · exact mem_union_right _ (mem_product.mpr ⟨mem_singleton.mpr h, hl⟩)
  refine (card_le_card_of_injOn idx map hinj.injOn).trans ((card_union_le _ _).trans ?_)
  rw [card_product, card_product, card_singleton, one_mul, mul_comm 16]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (List.toFinset_card_le _)) card_le_two

theorem leak_card_le (u : Site L) (times : Finset ℕ) :
    (univ.filter fun x : Wire L × Fin T =>
      coord x.1 = u ∧ x.2.val ∈ times).card ≤ 4 * times.card := by
  let idx (x : Wire L × Fin T) := (x.1, x.2.val)
  have hinj : Function.Injective idx :=
    fun _ _ e => Prod.ext (Prod.mk.inj e).1 (Fin.ext (Prod.mk.inj e).2)
  refine (card_le_card_of_injOn idx (t := wires u ×ˢ times) ?_ hinj.injOn).trans ?_
  · intro x hx
    obtain ⟨rfl, ht⟩ := (mem_filter.mp hx).2
    exact mem_product.mpr ⟨mem_wires _, ht⟩
  · rw [card_product]
    exact Nat.mul_le_mul_right _ (List.toFinset_card_le _)

theorem block_linkRate_le (hℓ : 1 ≤ ℓ) (b : Block L T ℓ) {p pL : ℝ} (hp : 0 ≤ p)
    (hpL : 0 ≤ pL) :
    linkRate (fun x => some (blockOf hℓ x)) (rate p pL) b ≤ blockRate ℓ p pL := by
  let times := Ico (b.2.val * ℓ) ((b.2.val + 1) * ℓ)
  have ht : times.card = ℓ := by simp [times, add_mul]
  have sub (x : Mech L T) (h : blockOf hℓ x = b) :
      mechSite x = b.1 ∧ (start x).val ∈ times :=
    ⟨congrArg Prod.fst h, block_interval hℓ x h⟩
  have hc : (univ.filter fun i : ChargedLocation L T => blockOf hℓ (.inl i) = b).card ≤
      16 * ℓ + 2 := by
    have bound := location_card_le (T := T) b.1 times
    rw [ht] at bound
    refine (card_le_card ?_).trans bound
    exact fun i h => mem_filter.mpr ⟨mem_univ _, sub (.inl i) (mem_filter.mp h).2⟩
  have hl : (univ.filter fun x : Wire L × Fin T => blockOf hℓ (.inr x) = b).card ≤ 4 * ℓ := by
    have bound := leak_card_le (T := T) b.1 times
    rw [ht] at bound
    refine (card_le_card ?_).trans bound
    exact fun x h => mem_filter.mpr ⟨mem_univ _, sub (.inr x) (mem_filter.mp h).2⟩
  rw [linkRate, sum_filter, Fintype.sum_sum_type]
  simp only [Option.some.injEq, rate, ← sum_filter, sum_const, nsmul_eq_mul, blockRate]
  exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hp)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hl) hpL)

/-- The block law is derived from the original, possibly correlated,
location and leakage law. A leak is charged only once, even if its footprint
straddles two time bins. -/
theorem block_noise (hℓ : 1 ≤ ℓ) {Ω : Type*} [Fintype Ω] (M : Ω → Finset (Mech L T))
    (w : Ω → ℝ) {p pL : ℝ} (hp : 0 ≤ p) (hpL : 0 ≤ pL)
    (noise : IsLocalStochastic (Mechanism.mechanismLaw M w) (rate p pL)) :
    IsLocalStochastic (Mechanism.mechanismLaw (fun ω => (M ω).image (blockOf hℓ)) w)
      (fun _ => blockRate ℓ p pL) := by
  let f := fun x : Mech L T => some (blockOf hℓ x)
  have himage (S : Finset (Mech L T)) : labelSet f S = S.image (blockOf hℓ) := by
    ext b
    simp [f]
  have law : Mechanism.mechanismLaw (fun ω => (M ω).image (blockOf hℓ)) w =
      pushWeight f (Mechanism.mechanismLaw M w) := by
    funext S
    unfold pushWeight Mechanism.mechanismLaw
    rw [sum_fiberwise_eq_sum_filter]
    simp [himage]
  rw [law]
  exact (noise.pushWeight f).mono fun b => block_linkRate_le hℓ b hp hpL

/-- A history explained by individual mechanisms is explained by their blocks. -/
theorem block_explains (hℓ : 1 ≤ ℓ) {F : FaultAssignment L T} {M : Finset (Mech L T)}
    (hF : Mechanism.Explains (footprint ℓ) F M) :
    Mechanism.Explains (blockFootprint ℓ) F (M.image (blockOf hℓ)) := by
  intro i hi
  obtain ⟨x, hx, hi⟩ := mem_biUnion.mp (hF hi)
  exact mem_biUnion.mpr ⟨_, mem_image_of_mem _ hx, footprint_subset_block hℓ x hi⟩

theorem block_distance (hL : 2 ≤ L) (ℓ : ℕ) (F : FaultAssignment L T) (K : Finset (Block L T ℓ))
    (hf : Mechanism.Explains (blockFootprint ℓ) F K)
    (silent : records hL (assignedRounds F) 1 = records hL (assignedRounds (emptyAssignment L T)) 1)
    (fail : CircuitLogicalFailure hL F (emptyAssignment L T)) : (L + 1) / 2 ≤ K.card := by
  have := spatial_distance hL _ Prod.fst
    (fun _ _ hi => (mem_blockFootprint.mp hi).2.2) F K hf silent fail
  omega

private theorem block_prefactor_le (hL : 2 ≤ L) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    (Fintype.card (Block L T ℓ) : ℝ) / ((L + 1) / 2 : ℕ) / (Real.exp 1 * 74) *
      (1 + 1 / (Real.exp 1 * 74)) * r ^ (((L + 1) / 2 + 1) / 2) / (1 - r) ≤
    (L : ℝ) * ((T + ℓ - 1) / ℓ : ℕ) / 100 * r ^ ((L + 3) / 4) / (1 - r) := by
  have hd : (0 : ℝ) < ((L + 1) / 2 : ℕ) := by exact_mod_cast (by omega : 0 < (L + 1) / 2)
  have pref : (Fintype.card (Block L T ℓ) : ℝ) / ((L + 1) / 2 : ℕ) ≤
      2 * (L : ℝ) * ((T + ℓ - 1) / ℓ : ℕ) := by
    apply (div_le_iff₀ hd).mpr
    simp only [Block, Site, Fintype.card_prod, Fintype.card_fin]
    exact_mod_cast (show L * L * ((T + ℓ - 1) / ℓ) ≤
        2 * L * ((T + ℓ - 1) / ℓ) * ((L + 1) / 2) from calc
      _ ≤ (2 * ((L + 1) / 2)) * L * ((T + ℓ - 1) / ℓ) := by gcongr; omega
      _ = _ := by ring)
  have he : 201 ≤ Real.exp 1 * 74 := by linarith [Real.exp_one_gt_d9]
  have hden := sub_pos.mpr hr
  rw [show ((L + 1) / 2 + 1) / 2 = (L + 3) / 4 by omega]
  apply div_le_div_of_nonneg_right _ hden.le
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr0 _)
  calc
    _ ≤ 2 * (L : ℝ) * ((T + ℓ - 1) / ℓ : ℕ) / 201 * (1 + 1 / 201) := by gcongr
    _ ≤ _ := by linarith [show 0 ≤ (L : ℝ) * ((T + ℓ - 1) / ℓ : ℕ) by positivity]

/-- **Inverse-linear leakage threshold at finite size**. For `r = blockRatio ℓ p pL < 1`,
the block decoder fails with probability at most
`L ⌈T/ℓ⌉ / 100 · r^⌈L/4⌉ / (1-r)`. The theorem concerns the actual output Pauli
modulo stabilizers and phase. No independence or promises on fault labels are required. -/
theorem block_failureMass_le (hL : 2 ≤ L) (hℓ : 1 ≤ ℓ)
    {Ω : Type*} [Fintype Ω] (A : Ω → FaultAssignment L T) (M : Ω → Finset (Mech L T))
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hexp : ∀ ω, Mechanism.Explains (footprint ℓ) (A ω) (M ω))
    {p pL : ℝ} (hp : 0 ≤ p) (hpL : 0 ≤ pL)
    (noise : IsLocalStochastic (Mechanism.mechanismLaw M w) (rate p pL))
    (hr : blockRatio ℓ p pL < 1) :
    Mechanism.failureMass hL (blockFootprint ℓ) A w ≤
      (L : ℝ) * ((T + ℓ - 1) / ℓ : ℕ) / 100 *
        blockRatio ℓ p pL ^ ((L + 3) / 4) / (1 - blockRatio ℓ p pL) := by
  have bound := Mechanism.failureMass_le_of_distance_ceil hL (blockFootprint ℓ) A _ w hw
    (fun ω => block_explains hℓ (hexp ω))
    (show 0 ≤ blockRate ℓ p pL by unfold blockRate; positivity) (block_noise hℓ M w hp hpL noise)
    (by omega : 1 ≤ (L + 1) / 2) (block_distance hL ℓ) (block_degree_le hL)
    (by decide) (by simpa [blockRatio] using hr)
  norm_num only [Nat.cast_ofNat] at bound
  exact bound.trans (block_prefactor_le hL (by unfold blockRate; positivity) hr)

/-- **Inverse-linear threshold for the original minimum-mechanism decoder.**
Only the witness is compressed. The decoder, footprints, local-stochastic
noise and physical failure event are those of `Leakage.failureMass_le`.
This improves both the old `ℓ⁻⁴` sufficient rate and the old `⌈L/(7ℓ)⌉` exponent. -/
theorem failureMass_le_compressed (hL : 2 ≤ L) (hℓ : 1 ≤ ℓ)
    {Ω : Type*} [Fintype Ω] (A : Ω → FaultAssignment L T) (M : Ω → Finset (Mech L T))
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hexp : ∀ ω, Mechanism.Explains (footprint ℓ) (A ω) (M ω))
    {p pL : ℝ} (hp : 0 ≤ p) (hpL : 0 ≤ pL)
    (noise : IsLocalStochastic (Mechanism.mechanismLaw M w) (rate p pL))
    (hr : compressedRatio ℓ p pL < 1) :
    Mechanism.failureMass hL (footprint ℓ) A w ≤
      (L : ℝ) * ((T + ℓ - 1) / ℓ : ℕ) / 100 *
        compressedRatio ℓ p pL ^ ((L + 3) / 4) / (1 - compressedRatio ℓ p pL) := by
  have bound := Mechanism.failureMass_le_of_compression hL _ _ (blockOf hℓ)
    (footprint_subset_block hℓ) A M w hw hexp noise
    (show 0 ≤ blockRate ℓ p pL by unfold blockRate; positivity)
    (fun b => block_linkRate_le hℓ b hp hpL) (by omega : 1 ≤ (L + 1) / 2)
    (block_distance hL ℓ) (block_degree_le hL) (by decide) (by simpa [compressedRatio] using hr)
  norm_num only [Nat.cast_ofNat] at bound
  exact bound.trans (block_prefactor_le hL (by unfold blockRate; positivity) hr)

end Toric.Extraction.Leakage
