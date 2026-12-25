/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExclusiveTie

/-!
# Lower bounds from many disjoint logicals: the parity argument

Let `G₁, …, Gₙ` be logicals at disjoint sets of sites, all flipping the same observables. A
decoder sees the same syndrome on `E` and on `E ∆ G_S` for every set `S` of blocks, and its output
changes by the flip `|S|` times: within each orbit it can be right on one parity class at most.
Under product noise the blocks are independent, and the decoder fails with probability at least
`(1 - ∏ᵢ (1 - Sᵢ)) / 2`, where `Sᵢ` is the weight on block `i` of the lighter configuration of each
flipped pair. With `n` blocks of weight `Sᵢ ≥ s` this is `(1 - (1 - s)^n) / 2`: it grows linearly
in `n` while `n s` is small and saturates at `1/2`.

The proof is an induction on the blocks. Conditioning on block `j` (`sum_mul_sum_replace`), the
remaining blocks satisfy the hypothesis for every configuration of block `j`; the two members of
a flipped pair of block `j` see outcomes that differ by the flip, so one of them is wrong
(`pair_lower`).

## Main definitions

* `ParityLower.wt q c`: the product weight `∏ₛ q s (c s)` of a configuration.
* `ParityLower.replace A c u`: the configuration equal to `u` on `A` and to `c` off `A`.
* `ParityLower.pairMass σ q G`: the weight `S` of the lighter member of each flipped pair.

## Main results

* `ParityLower.sum_mul_sum_replace`: conditioning on the sites `A`.
* `ParityLower.pair_lower`: one flipped pair of blocks.
* `ParityLower.parity_lower`: **the parity lower bound**.
* `ParityLower.choose_mul_le_pairMass`: the pair mass under exclusive noise.
* `MinWeightConverse.le_tvDist_mixedDecodedOutLaw_parity`: the parity lower bound for every
  decoder.
-/

open Finset

namespace ParityLower

section Generic

variable {Site α : Type*} [Fintype Site] [DecidableEq Site] [Fintype α] [DecidableEq α]

/-- The product weight of a configuration. -/
def wt (q : Site → α → ℝ) (c : Site → α) : ℝ := ∏ s, q s (c s)

/-- The configuration equal to `u` on `A` and to `c` off `A`. -/
def replace (A : Finset Site) (c u : Site → α) : Site → α := fun s => if s ∈ A then u s else c s

omit [Fintype Site] [Fintype α] [DecidableEq α] in
theorem replace_replace (A : Finset Site) (c u : Site → α) :
    replace A (replace A u c) (replace A c u) = u := by
  funext s
  simp only [replace]
  split_ifs <;> rfl

omit [Fintype α] [DecidableEq α] in
theorem wt_mul_wt_replace (q : Site → α → ℝ) (A : Finset Site) (c u : Site → α) :
    wt q u * wt q c = wt q (replace A c u) * wt q (replace A u c) := by
  simp only [wt, ← prod_mul_distrib]
  refine prod_congr rfl fun s _ => ?_
  simp only [replace]
  split_ifs
  · rfl
  · ring

omit [DecidableEq α] in
/-- **Conditioning on the sites `A`.** Averaging, over the configuration `u` of `A`, the expectation
of `g` with `A` set to `u` gives back the expectation of `g`, up to the total weight. -/
theorem sum_mul_sum_replace (q : Site → α → ℝ) (A : Finset Site) (g : (Site → α) → ℝ) :
    ∑ u, wt q u * ∑ c, wt q c * g (replace A c u) = (∑ c, wt q c) * ∑ c, wt q c * g c := by
  let e : (Site → α) × (Site → α) ≃ (Site → α) × (Site → α) :=
    { toFun := fun p => (replace A p.2 p.1, replace A p.1 p.2)
      invFun := fun p => (replace A p.2 p.1, replace A p.1 p.2)
      left_inv := fun p => by
        simp only
        rw [replace_replace, replace_replace]
      right_inv := fun p => by
        simp only
        rw [replace_replace, replace_replace] }
  calc ∑ u, wt q u * ∑ c, wt q c * g (replace A c u)
      = ∑ p : (Site → α) × (Site → α), wt q p.1 * wt q p.2 * g (replace A p.2 p.1) := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun u _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun c _ => by ring
    _ = ∑ p : (Site → α) × (Site → α), wt q p.1 * wt q p.2 * g p.1 := by
        refine Fintype.sum_equiv e _ _ fun p => ?_
        change wt q p.1 * wt q p.2 * g (replace A p.2 p.1) =
          wt q (replace A p.2 p.1) * wt q (replace A p.1 p.2) * g (replace A p.2 p.1)
        rw [wt_mul_wt_replace q A p.2 p.1]
    _ = (∑ c, wt q c) * ∑ c, wt q c * g c := by
        rw [Fintype.sum_prod_type, sum_mul_sum, sum_comm]
        exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

/-- **One flipped pair of blocks.** Let `τ` be an involution of the configurations `C`, and let
`P u ≥ L` with `P u + P (τ u) ≥ 1` on `C`. Then the average of `P` under a probability weight `w`
is at least `S/2 + L (1 - S)`, where `S` is the weight of the lighter member of each pair. -/
theorem pair_lower {β : Type*} [Fintype β] (w P : β → ℝ) (C : β → Prop) [DecidablePred C]
    (τ : β → β) (hw0 : ∀ u, 0 ≤ w u) (hw1 : ∑ u, w u = 1) (hτC : ∀ u, C u → C (τ u))
    (hττ : ∀ u, C u → τ (τ u) = u) {L : ℝ} (hL : ∀ u, L ≤ P u)
    (hP : ∀ u, C u → 1 ≤ P u + P (τ u)) :
    (∑ u with C u, min (w u) (w (τ u))) / 2 + L * (1 - ∑ u with C u, min (w u) (w (τ u))) ≤
      ∑ u, w u * P u := by
  set S := ∑ u with C u, min (w u) (w (τ u))
  have hswap : ∀ f : β → ℝ, ∑ u with C u, f (τ u) = ∑ u with C u, f u := fun f =>
    sum_nbij' τ τ (fun u hu => by simpa using hτC u (by simpa using hu))
      (fun u hu => by simpa using hτC u (by simpa using hu))
      (fun u hu => hττ u (by simpa using hu)) (fun u hu => hττ u (by simpa using hu))
      fun _ _ => rfl
  have hpair : ∀ u, C u → min (w u) (w (τ u)) + (w u + w (τ u) - 2 * min (w u) (w (τ u))) * L ≤
      w u * P u + w (τ u) * P (τ u) := by
    intro u hu
    have h1 := hP u hu
    have h2 := hL u
    have h3 := hL (τ u)
    have hm1 : min (w u) (w (τ u)) ≤ w u := min_le_left _ _
    have hm2 : min (w u) (w (τ u)) ≤ w (τ u) := min_le_right _ _
    have hm0 : 0 ≤ min (w u) (w (τ u)) := le_min (hw0 u) (hw0 (τ u))
    nlinarith
  have hC : (∑ u with C u, w u * P u) * 2 ≥
      S + (2 * ∑ u with C u, w u - 2 * S) * L := by
    have e1 := hswap (fun u => w u * P u)
    have e2 := hswap w
    have hs := sum_le_sum fun u (hu : u ∈ univ.filter C) => hpair u (mem_filter.1 hu).2
    have ea : ∑ u with C u, (w u * P u + w (τ u) * P (τ u)) = 2 * ∑ u with C u, w u * P u := by
      rw [sum_add_distrib, e1]; ring
    have eb : ∑ u with C u, (min (w u) (w (τ u)) +
        (w u + w (τ u) - 2 * min (w u) (w (τ u))) * L) =
        S + (2 * ∑ u with C u, w u - 2 * S) * L := by
      rw [sum_add_distrib, ← sum_mul, sum_sub_distrib, sum_add_distrib, e2, ← mul_sum]
      ring
    rw [ea, eb] at hs
    linarith
  have hN : L * ∑ u with ¬ C u, w u ≤ ∑ u with ¬ C u, w u * P u := by
    rw [mul_sum]
    exact sum_le_sum fun u _ => by nlinarith [hw0 u, hL u]
  have htot := sum_filter_add_sum_filter_not univ C w
  rw [hw1] at htot
  have h4 : L * ∑ u with C u, w u + L * ∑ u with ¬ C u, w u = L := by
    rw [← mul_add, htot, mul_one]
  rw [← sum_filter_add_sum_filter_not univ C (fun u => w u * P u)]
  linarith

end Generic

section Exclusive

open ExclusivePairs

variable {Loc Site : Type*} [Fintype Loc] [DecidableEq Loc] [Fintype Site] [DecidableEq Site]
variable {σ : Loc → Site}

variable (σ) in
/-- Every site of `G` is either off or switched to its mechanism of `G`. -/
def IsCol (G : Finset Loc) (c : Site → Option Loc) : Prop :=
  ∀ g ∈ G, c (σ g) = none ∨ c (σ g) = some g

instance (G : Finset Loc) (c : Site → Option Loc) : Decidable (IsCol σ G c) := by
  unfold IsCol; infer_instance

variable (σ) in
/-- The weight of the lighter member of each pair of configurations of `G` exchanged by the flip
of `G`. -/
noncomputable def pairMass (q : Site → Option Loc → ℝ) (G : Finset Loc) : ℝ :=
  ∑ u with IsCol σ G u, min (wt q u) (wt q (toggle σ G u))

omit [Fintype Loc] [DecidableEq Loc] [Fintype Site] in
theorem toggle_congr {G : Finset Loc} {c c' : Site → Option Loc} {s : Site} (h : c s = c' s) :
    toggle σ G c s = toggle σ G c' s := by
  unfold toggle
  rw [h]

omit [Fintype Loc] [DecidableEq Loc] [Fintype Site] in
/-- Flipping a block disjoint from `A` commutes with setting `A`. -/
theorem toggle_replace_of_disjoint {G : Finset Loc} {A : Finset Site} (h : Disjoint (G.image σ) A)
    (c u : Site → Option Loc) :
    toggle σ G (replace A c u) = replace A (toggle σ G c) u := by
  funext s
  by_cases hs : s ∈ A
  · have hs' : s ∉ G.image σ := fun h' => disjoint_left.1 h h' hs
    rw [toggle_of_not_mem hs']
    simp only [replace, hs, ↓reduceIte]
  · simp only [replace, hs, ↓reduceIte]
    exact toggle_congr (by simp only [replace, hs, ↓reduceIte])

omit [Fintype Loc] [DecidableEq Loc] [Fintype Site] in
/-- Flipping the block whose sites are `A` acts on the configuration set on `A`. -/
theorem toggle_replace_self {G : Finset Loc} (c u : Site → Option Loc) :
    toggle σ G (replace (G.image σ) c u) = replace (G.image σ) c (toggle σ G u) := by
  funext s
  by_cases hs : s ∈ G.image σ
  · simp only [replace, hs, ↓reduceIte]
    exact toggle_congr (by simp only [replace, hs, ↓reduceIte])
  · rw [toggle_of_not_mem hs]
    simp only [replace, hs, ↓reduceIte]

omit [Fintype Loc] [DecidableEq Loc] [Fintype Site] in
theorem isCol_replace_of_disjoint {G : Finset Loc} {A : Finset Site} (h : Disjoint (G.image σ) A)
    (c u : Site → Option Loc) : IsCol σ G (replace A c u) ↔ IsCol σ G c := by
  have e : ∀ g ∈ G, replace A c u (σ g) = c (σ g) := fun g hg => by
    have : σ g ∉ A := fun h' => disjoint_left.1 h (mem_image_of_mem σ hg) h'
    simp only [replace, this, ↓reduceIte]
  exact ⟨fun hc g hg => e g hg ▸ hc g hg, fun hc g hg => (e g hg).symm ▸ hc g hg⟩

omit [Fintype Loc] [DecidableEq Loc] [Fintype Site] in
theorem isCol_replace_self {G : Finset Loc} (c u : Site → Option Loc) :
    IsCol σ G (replace (G.image σ) c u) ↔ IsCol σ G u := by
  have e : ∀ g ∈ G, replace (G.image σ) c u (σ g) = u (σ g) := fun g hg => by
    simp only [replace, mem_image_of_mem σ hg, ↓reduceIte]
  exact ⟨fun hc g hg => e g hg ▸ hc g hg, fun hc g hg => (e g hg).symm ▸ hc g hg⟩

omit [DecidableEq Loc] in
theorem sum_wt_eq_one {q : Site → Option Loc → ℝ} (hq1 : ∀ s, ∑ a, q s a = 1) :
    ∑ c : Site → Option Loc, wt q c = 1 := by
  simp only [wt]
  rw [← Fintype.prod_sum]
  simp [hq1]

omit [Fintype Loc] [DecidableEq Loc] [DecidableEq Site] in
theorem wt_nonneg {q : Site → Option Loc → ℝ} (hq0 : ∀ s a, 0 ≤ q s a) (c : Site → Option Loc) :
    0 ≤ wt q c :=
  prod_nonneg fun s _ => hq0 s _

theorem pairMass_le_one {q : Site → Option Loc → ℝ} (hq0 : ∀ s a, 0 ≤ q s a)
    (hq1 : ∀ s, ∑ a, q s a = 1) (G : Finset Loc) : pairMass σ q G ≤ 1 :=
  calc pairMass σ q G ≤ ∑ u with IsCol σ G u, wt q u := sum_le_sum fun _ _ => min_le_left _ _
    _ ≤ ∑ u, wt q u := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun u _ _ => wt_nonneg hq0 u
    _ = 1 := sum_wt_eq_one hq1

/-- **The parity lower bound.** Under product noise `q` (a probability distribution at every
site), let the blocks `G i`, `i ∈ 𝓑`, sit at pairwise disjoint sites, and let the outcome `y`
change by the involution `flip` whenever one block is flipped. Then `y` misses every target `x`
with `flip x ≠ x` with probability at least `(1 - ∏ᵢ (1 - Sᵢ)) / 2`, where `Sᵢ` is the pair mass
of block `i`. -/
theorem parity_lower (q : Site → Option Loc → ℝ) (hq0 : ∀ s a, 0 ≤ q s a)
    (hq1 : ∀ s, ∑ a, q s a = 1) {ι : Type*} (G : ι → Finset Loc)
    {Out : Type*} [DecidableEq Out] (flip : Out → Out) (𝓑 : Finset ι) :
    (∀ i ∈ 𝓑, Set.InjOn σ (G i)) →
    (∀ i ∈ 𝓑, ∀ j ∈ 𝓑, i ≠ j → Disjoint ((G i).image σ) ((G j).image σ)) →
    ∀ y : (Site → Option Loc) → Out,
      (∀ i ∈ 𝓑, ∀ c, IsCol σ (G i) c → y (toggle σ (G i) c) = flip (y c)) →
      ∀ x, flip x ≠ x →
        (1 - ∏ i ∈ 𝓑, (1 - pairMass σ q (G i))) / 2 ≤
          ∑ c, wt q c * (if y c ≠ x then 1 else 0) := by
  classical
  have hZ := sum_wt_eq_one hq1
  have hw0 := wt_nonneg hq0
  induction 𝓑 using Finset.induction_on with
  | empty =>
    intro _ _ y _ x _
    rw [prod_empty, sub_self, zero_div]
    exact sum_nonneg fun c _ => mul_nonneg (hw0 c) (by split_ifs <;> norm_num)
  | insert j 𝓑 hj ih =>
    intro hinj hdisj y hy x hx
    set A := (G j).image σ with hA
    have hdA : ∀ i ∈ 𝓑, Disjoint ((G i).image σ) A := fun i hi =>
      hdisj i (mem_insert_of_mem hi) j (mem_insert_self j 𝓑) fun h => hj (h ▸ hi)
    set P : (Site → Option Loc) → ℝ := fun u =>
      ∑ c, wt q c * (if y (replace A c u) ≠ x then 1 else 0) with hP
    set L := (1 - ∏ i ∈ 𝓑, (1 - pairMass σ q (G i))) / 2 with hL
    have hLP : ∀ u, L ≤ P u := fun u =>
      ih (fun i hi => hinj i (mem_insert_of_mem hi))
        (fun i hi i' hi' h => hdisj i (mem_insert_of_mem hi) i' (mem_insert_of_mem hi') h)
        (fun c => y (replace A c u)) (fun i hi c hc => by
          rw [← toggle_replace_of_disjoint (hdA i hi)]
          exact hy i (mem_insert_of_mem hi) _ ((isCol_replace_of_disjoint (hdA i hi) c u).2 hc))
        x hx
    have hpair : ∀ u, IsCol σ (G j) u → 1 ≤ P u + P (toggle σ (G j) u) := by
      intro u hu
      have e : P (toggle σ (G j) u) =
          ∑ c, wt q c * (if flip (y (replace A c u)) ≠ x then 1 else 0) := by
        refine sum_congr rfl fun c _ => ?_
        rw [hA, ← toggle_replace_self, hy j (mem_insert_self j 𝓑) _
          ((isCol_replace_self c u).2 hu)]
      rw [e, hP, ← sum_add_distrib]
      refine hZ.symm.le.trans (sum_le_sum fun c _ => ?_)
      rw [← mul_add]
      refine le_mul_of_one_le_right (hw0 c) ?_
      by_cases h : y (replace A c u) = x
      · simp [h, hx]
      · simp only [ne_eq, h, not_false_eq_true, ↓reduceIte]
        split_ifs <;> norm_num
    have hmain := pair_lower (wt q) P (IsCol σ (G j)) (toggle σ (G j)) hw0 hZ
      (fun u _ => isCol_toggle (hinj j (mem_insert_self j 𝓑)) u)
      (fun u hu => toggle_toggle hu) hLP hpair
    have hcond : ∑ u, wt q u * P u = ∑ c, wt q c * (if y c ≠ x then 1 else 0) := by
      rw [hP, sum_mul_sum_replace q A (fun c => if y c ≠ x then 1 else 0), hZ, one_mul]
    rw [hcond] at hmain
    rw [prod_insert hj]
    calc (1 - (1 - pairMass σ q (G j)) * ∏ i ∈ 𝓑, (1 - pairMass σ q (G i))) / 2
        = pairMass σ q (G j) / 2 + L * (1 - pairMass σ q (G j)) := by rw [hL]; ring
      _ ≤ _ := hmain

/-- **The pair mass under exclusive noise.** With rate `r ≤ 1` per mechanism and total rate at
most `p ≤ 1` per site, the pair mass of a block `G` at distinct sites is at least
`C(|G|, k) r^k (1 - p)^k` for every `k` with `|G| < 2k ≤ 2|G|`. -/
theorem choose_mul_le_pairMass {G : Finset Loc} (hG : Set.InjOn σ G) {k : ℕ}
    (hk : G.card < 2 * k) (hkG : k ≤ G.card) {r p : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : ∀ s, ∑ l with σ l = s, r ≤ p) :
    (G.card.choose k : ℝ) * (r ^ k * (1 - p) ^ k) ≤
      pairMass σ (siteProb σ fun _ => r) G := by
  have hq1 : ∀ s, ∑ l with σ l = s, r ≤ 1 := fun s => (hq s).trans hp1
  have h1p : 0 ≤ 1 - p := by linarith
  set A := univ.filter (fun c : Site → Option Loc =>
    (∀ g ∈ G, c (σ g) = none ∨ c (σ g) = some g) ∧ (onSet σ G c).card = k)
  have hlow : ∀ c ∈ A, r ^ k * (1 - p) ^ k * offProd σ r G c ≤
      min (wt (siteProb σ fun _ => r) c) (wt (siteProb σ fun _ => r) (toggle σ G c)) := by
    intro c hc
    obtain ⟨hcol, hcard⟩ := (mem_filter.1 hc).2
    have hoff := offProd_nonneg hr0 hq1 G c
    refine le_min ?_ ?_
    · simp only [wt]
      rw [prod_siteProb_eq hG]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ (le_prod_col hr0 hp1 hq hcol)) hoff
      rw [hcard]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h1p (by linarith) (by omega))
        (pow_nonneg hr0 _)
    · simp only [wt]
      rw [prod_siteProb_eq hG, offProd_toggle]
      refine mul_le_mul_of_nonneg_right
        (le_trans ?_ (le_prod_col hr0 hp1 hq (isCol_toggle hG c))) hoff
      rw [onSet_toggle hG hcol, card_sdiff_of_subset (onSet_subset G c), hcard,
        show G.card - (G.card - k) = k by omega]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr0 hr1 (by omega))
        (pow_nonneg h1p _)
  have hsub : A ⊆ univ.filter (IsCol σ G) := fun c hc =>
    mem_filter.2 ⟨mem_univ _, (mem_filter.1 hc).2.1⟩
  have hnn : ∀ c, 0 ≤ min (wt (siteProb σ fun _ => r) c)
      (wt (siteProb σ fun _ => r) (toggle σ G c)) := fun c =>
    le_min (wt_nonneg (fun s a => siteProb_nonneg (fun _ => hr0) hq1 s a) c)
      (wt_nonneg (fun s a => siteProb_nonneg (fun _ => hr0) hq1 s a) _)
  calc (G.card.choose k : ℝ) * (r ^ k * (1 - p) ^ k)
      = ∑ c ∈ A, r ^ k * (1 - p) ^ k * offProd σ r G c := by
        rw [← mul_sum, sum_offProd_eq_choose hG k]; ring
    _ ≤ ∑ c ∈ A, min (wt (siteProb σ fun _ => r) c)
          (wt (siteProb σ fun _ => r) (toggle σ G c)) := sum_le_sum hlow
    _ ≤ pairMass σ (siteProb σ fun _ => r) G :=
        sum_le_sum_of_subset_of_nonneg hsub fun c _ _ => hnn c

/-- **The pair mass under exclusive noise, half-splits included.** As `choose_mul_le_pairMass`,
for every `k` with `|G| ≤ 2k ≤ 2|G|`: for even `|G|`, the splits into two halves count too. -/
theorem choose_mul_le_pairMass_of_le {G : Finset Loc} (hG : Set.InjOn σ G) {k : ℕ}
    (hk : G.card ≤ 2 * k) (hkG : k ≤ G.card) {r p : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : ∀ s, ∑ l with σ l = s, r ≤ p) :
    (G.card.choose k : ℝ) * (r ^ k * (1 - p) ^ k) ≤
      pairMass σ (siteProb σ fun _ => r) G := by
  have hq1 : ∀ s, ∑ l with σ l = s, r ≤ 1 := fun s => (hq s).trans hp1
  have h1p : 0 ≤ 1 - p := by linarith
  set A := univ.filter (fun c : Site → Option Loc =>
    (∀ g ∈ G, c (σ g) = none ∨ c (σ g) = some g) ∧ (onSet σ G c).card = k)
  have hlow : ∀ c ∈ A, r ^ k * (1 - p) ^ k * offProd σ r G c ≤
      min (wt (siteProb σ fun _ => r) c) (wt (siteProb σ fun _ => r) (toggle σ G c)) := by
    intro c hc
    obtain ⟨hcol, hcard⟩ := (mem_filter.1 hc).2
    have hoff := offProd_nonneg hr0 hq1 G c
    refine le_min ?_ ?_
    · simp only [wt]
      rw [prod_siteProb_eq hG]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ (le_prod_col hr0 hp1 hq hcol)) hoff
      rw [hcard]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h1p (by linarith) (by omega))
        (pow_nonneg hr0 _)
    · simp only [wt]
      rw [prod_siteProb_eq hG, offProd_toggle]
      refine mul_le_mul_of_nonneg_right
        (le_trans ?_ (le_prod_col hr0 hp1 hq (isCol_toggle hG c))) hoff
      rw [onSet_toggle hG hcol, card_sdiff_of_subset (onSet_subset G c), hcard,
        show G.card - (G.card - k) = k by omega]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr0 hr1 (by omega))
        (pow_nonneg h1p _)
  have hsub : A ⊆ univ.filter (IsCol σ G) := fun c hc =>
    mem_filter.2 ⟨mem_univ _, (mem_filter.1 hc).2.1⟩
  have hnn : ∀ c, 0 ≤ min (wt (siteProb σ fun _ => r) c)
      (wt (siteProb σ fun _ => r) (toggle σ G c)) := fun c =>
    le_min (wt_nonneg (fun s a => siteProb_nonneg (fun _ => hr0) hq1 s a) c)
      (wt_nonneg (fun s a => siteProb_nonneg (fun _ => hr0) hq1 s a) _)
  calc (G.card.choose k : ℝ) * (r ^ k * (1 - p) ^ k)
      = ∑ c ∈ A, r ^ k * (1 - p) ^ k * offProd σ r G c := by
        rw [← mul_sum, sum_offProd_eq_choose hG k]; ring
    _ ≤ ∑ c ∈ A, min (wt (siteProb σ fun _ => r) c)
          (wt (siteProb σ fun _ => r) (toggle σ G c)) := sum_le_sum hlow
    _ ≤ pairMass σ (siteProb σ fun _ => r) G :=
        sum_le_sum_of_subset_of_nonneg hsub fun c _ _ => hnn c


end Exclusive

end ParityLower

namespace MinWeightConverse

open Matrix ComposableFT ExclusivePairs ParityLower

/-- **The parity lower bound for every decoder.** Let the clean detectors and observables be
deterministic, and let the blocks `G i`, `i ∈ 𝓑`, be undetectable sets of mechanisms at pairwise
disjoint sites, all flipping the observables by the same `v ≠ 0`. Under exclusive noise with rate
`r` per mechanism and total rate at most `p ≤ 1` per site, every decoder is at least
`(1 - ∏ᵢ (1 - Sᵢ)) / 2` away from the ideal outcome, where `Sᵢ` is the pair mass of block `i`. -/
theorem le_tvDist_mixedDecodedOutLaw_parity {Q D O : Type} [Fintype Q] [DecidableEq Q]
    [Fintype D] [Fintype O] [DecidableEq D] [DecidableEq O]
    (c : FlatCircuit Q) (δ : DetectorData c D O) (Λ : FaultModel c) (dec : Decoder (dem c δ Λ))
    (ρ : Matrix (Q → F2) (Q → F2) ℂ) (d₀ : D → F2) (o₀ : O → F2)
    (hdet : ∀ x, FlatCircuit.cleanDetObsProb c δ ρ x = if x = (d₀, o₀) then 1 else 0)
    {Site : Type*} [Fintype Site] [DecidableEq Site] {σ : Λ.Mech → Site}
    {ι : Type*} (G : ι → Finset Λ.Mech) (𝓑 : Finset ι) (hinj : ∀ i ∈ 𝓑, Set.InjOn σ (G i))
    (hdisj : ∀ i ∈ 𝓑, ∀ j ∈ 𝓑, i ≠ j → Disjoint ((G i).image σ) ((G j).image σ))
    {v : O → F2} (hv : v ≠ 0) (hH : ∀ i ∈ 𝓑, (dem c δ Λ).H *ᵥ F2.indicator (G i) = 0)
    (hL : ∀ i ∈ 𝓑, (dem c δ Λ).L *ᵥ F2.indicator (G i) = v) {r p : ℝ} (hr0 : 0 ≤ r)
    (hp1 : p ≤ 1) (hq : ∀ s, ∑ l with σ l = s, r ≤ p) :
    (1 - ∏ i ∈ 𝓑, (1 - pairMass σ (siteProb σ fun _ => r) (G i))) / 2 ≤
      statDist (mixedDecodedOutLaw c δ Λ dec d₀ ρ (exclusiveWeight σ fun _ => r))
        (liftIdeal (PostSelect.dirac o₀)) := by
  rw [liftIdeal_delta]
  have hfun : (fun E : Finset Λ.Mech => decodedOutLaw c δ Λ dec d₀ ρ (F2.indicator E)) =
      fun E => PostSelect.dirac (decodeDetObs (dem c δ Λ) dec d₀
        (d₀ + (dem c δ Λ).H *ᵥ F2.indicator E, o₀ + (dem c δ Λ).L *ᵥ F2.indicator E)) :=
    funext fun E => decodedOutLaw_eq_delta_of_det c δ Λ dec ρ d₀ o₀ hdet _
  unfold mixedDecodedOutLaw
  rw [hfun]
  set y : Finset Λ.Mech → Option (O → F2) := fun E => decodeDetObs (dem c δ Λ) dec d₀
    (d₀ + (dem c δ Λ).H *ᵥ F2.indicator E, o₀ + (dem c δ Λ).L *ᵥ F2.indicator E) with hy
  have hq1 : ∀ s, ∑ l with σ l = s, r ≤ 1 := fun s => (hq s).trans hp1
  have hls := isLocalStochastic_exclusiveWeight (σ := σ) (q := fun _ => r) (fun _ => hr0) hq1
  refine le_trans ?_ (le_tvDist_mixedLaw_delta hls.nonneg hls.sum_eq_one y (some o₀)
    (univ.filter fun E => y E ≠ some o₀) fun E hE => (mem_filter.1 hE).2)
  rw [sum_exclusiveWeight (fun E => y E ≠ some o₀)]
  have hpar : ∀ i ∈ 𝓑, ∀ c', IsCol σ (G i) c' → y (choicePath σ (toggle σ (G i) c')) =
      Option.map (· + v) (y (choicePath σ c')) := by
    intro i hi c' hc'
    rw [choicePath_toggle (hinj i hi) hc']
    simp only [hy]
    rw [F2.indicator_symmDiff, mulVec_add, mulVec_add, hH i hi, hL i hi, add_zero]
    simp only [decodeDetObs]
    split_ifs
    · simp only [Option.map_some, Option.some.injEq]
      abel
    · rfl
  have hx : Option.map (· + v) (some o₀) ≠ some o₀ := by
    intro h
    simp only [Option.map_some, Option.some.injEq, add_eq_left] at h
    exact hv h
  refine (parity_lower (siteProb σ fun _ => r) (fun s a => siteProb_nonneg (fun _ => hr0) hq1 s a)
    (fun s => sum_siteProb s) G (Option.map (· + v)) 𝓑 hinj hdisj
    (fun c' => y (choicePath σ c')) hpar (some o₀) hx).trans_eq (sum_congr rfl fun c' _ => ?_)
  simp only [wt]
  split_ifs <;> simp

/-- **The parity lower bound with equal blocks.** If every block `G i`, `i ∈ 𝓑`, has `N`
mechanisms, then every decoder is at least `(1 - (1 - C(N, k) r^k (1 - p)^k)^|𝓑|) / 2` away from
the ideal outcome, for every `k` with `N < 2k ≤ 2N`. With one block per round, this grows
linearly in the number of rounds as long as it is small. -/
theorem le_tvDist_mixedDecodedOutLaw_parity_pow {Q D O : Type} [Fintype Q] [DecidableEq Q]
    [Fintype D] [Fintype O] [DecidableEq D] [DecidableEq O]
    (c : FlatCircuit Q) (δ : DetectorData c D O) (Λ : FaultModel c) (dec : Decoder (dem c δ Λ))
    (ρ : Matrix (Q → F2) (Q → F2) ℂ) (d₀ : D → F2) (o₀ : O → F2)
    (hdet : ∀ x, FlatCircuit.cleanDetObsProb c δ ρ x = if x = (d₀, o₀) then 1 else 0)
    {Site : Type*} [Fintype Site] [DecidableEq Site] {σ : Λ.Mech → Site}
    {ι : Type*} (G : ι → Finset Λ.Mech) (𝓑 : Finset ι) (hinj : ∀ i ∈ 𝓑, Set.InjOn σ (G i))
    (hdisj : ∀ i ∈ 𝓑, ∀ j ∈ 𝓑, i ≠ j → Disjoint ((G i).image σ) ((G j).image σ))
    {v : O → F2} (hv : v ≠ 0) (hH : ∀ i ∈ 𝓑, (dem c δ Λ).H *ᵥ F2.indicator (G i) = 0)
    (hL : ∀ i ∈ 𝓑, (dem c δ Λ).L *ᵥ F2.indicator (G i) = v) {N k : ℕ}
    (hN : ∀ i ∈ 𝓑, (G i).card = N) (hk : N < 2 * k) (hkN : k ≤ N) {r p : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : ∀ s, ∑ l with σ l = s, r ≤ p) :
    (1 - (1 - (N.choose k : ℝ) * (r ^ k * (1 - p) ^ k)) ^ 𝓑.card) / 2 ≤
      statDist (mixedDecodedOutLaw c δ Λ dec d₀ ρ (exclusiveWeight σ fun _ => r))
        (liftIdeal (PostSelect.dirac o₀)) := by
  refine le_trans ?_ (le_tvDist_mixedDecodedOutLaw_parity c δ Λ dec ρ d₀ o₀ hdet G 𝓑 hinj
    hdisj hv hH hL hr0 hp1 hq)
  have hq1 : ∀ s, ∑ l with σ l = s, r ≤ 1 := fun s => (hq s).trans hp1
  have hprod : ∏ i ∈ 𝓑, (1 - pairMass σ (siteProb σ fun _ => r) (G i)) ≤
      (1 - (N.choose k : ℝ) * (r ^ k * (1 - p) ^ k)) ^ 𝓑.card := by
    rw [← prod_const]
    refine Finset.prod_le_prod₀ (fun i _ => ?_) fun i hi => ?_
    · have := pairMass_le_one (σ := σ) (fun s a => siteProb_nonneg (fun _ => hr0) hq1 s a)
        (fun s => sum_siteProb s) (G i)
      linarith
    · have h := choose_mul_le_pairMass (hinj i hi) (k := k) (by rw [hN i hi]; exact hk)
        (by rw [hN i hi]; exact hkN) hr0 hr1 hp0 hp1 hq
      rw [hN i hi] at h
      linarith
  linarith

/-- **The parity lower bound for every decoder, half-splits included.** As
`le_tvDist_mixedDecodedOutLaw_parity_pow`, for every `k` with `N ≤ 2k ≤ 2N`. -/
theorem le_tvDist_mixedDecodedOutLaw_parity_pow_of_le {Q D O : Type} [Fintype Q] [DecidableEq Q]
    [Fintype D] [Fintype O] [DecidableEq D] [DecidableEq O]
    (c : FlatCircuit Q) (δ : DetectorData c D O) (Λ : FaultModel c) (dec : Decoder (dem c δ Λ))
    (ρ : Matrix (Q → F2) (Q → F2) ℂ) (d₀ : D → F2) (o₀ : O → F2)
    (hdet : ∀ x, FlatCircuit.cleanDetObsProb c δ ρ x = if x = (d₀, o₀) then 1 else 0)
    {Site : Type*} [Fintype Site] [DecidableEq Site] {σ : Λ.Mech → Site}
    {ι : Type*} (G : ι → Finset Λ.Mech) (𝓑 : Finset ι) (hinj : ∀ i ∈ 𝓑, Set.InjOn σ (G i))
    (hdisj : ∀ i ∈ 𝓑, ∀ j ∈ 𝓑, i ≠ j → Disjoint ((G i).image σ) ((G j).image σ))
    {v : O → F2} (hv : v ≠ 0) (hH : ∀ i ∈ 𝓑, (dem c δ Λ).H *ᵥ F2.indicator (G i) = 0)
    (hL : ∀ i ∈ 𝓑, (dem c δ Λ).L *ᵥ F2.indicator (G i) = v) {N k : ℕ}
    (hN : ∀ i ∈ 𝓑, (G i).card = N) (hk : N ≤ 2 * k) (hkN : k ≤ N) {r p : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : ∀ s, ∑ l with σ l = s, r ≤ p) :
    (1 - (1 - (N.choose k : ℝ) * (r ^ k * (1 - p) ^ k)) ^ 𝓑.card) / 2 ≤
      statDist (mixedDecodedOutLaw c δ Λ dec d₀ ρ (exclusiveWeight σ fun _ => r))
        (liftIdeal (PostSelect.dirac o₀)) := by
  refine le_trans ?_ (le_tvDist_mixedDecodedOutLaw_parity c δ Λ dec ρ d₀ o₀ hdet G 𝓑 hinj
    hdisj hv hH hL hr0 hp1 hq)
  have hq1 : ∀ s, ∑ l with σ l = s, r ≤ 1 := fun s => (hq s).trans hp1
  have hprod : ∏ i ∈ 𝓑, (1 - pairMass σ (siteProb σ fun _ => r) (G i)) ≤
      (1 - (N.choose k : ℝ) * (r ^ k * (1 - p) ^ k)) ^ 𝓑.card := by
    rw [← prod_const]
    refine Finset.prod_le_prod₀ (fun i _ => ?_) fun i hi => ?_
    · have := pairMass_le_one (σ := σ) (fun s a => siteProb_nonneg (fun _ => hr0) hq1 s a)
        (fun s => sum_siteProb s) (G i)
      linarith
    · have h := choose_mul_le_pairMass_of_le (hinj i hi) (k := k) (by rw [hN i hi]; exact hk)
        (by rw [hN i hi]; exact hkN) hr0 hr1 hp0 hp1 hq
      rw [hN i hi] at h
      linarith
  linarith


end MinWeightConverse
