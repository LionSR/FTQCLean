/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.DecoderFailure
import FTQCLean.FT.Noise.ExclusiveLower

/-!
# Lower bounds for every decoder under exclusive noise: the parity argument

Let `G₁, …, Gₙ` be logical operators at disjoint sets of sites, all flipping the same observables.
A decoder sees the same syndrome on `E` and on `E ∆ G_S` for every set `S` of blocks, and the
residual changes by the flip `|S|` times: within each orbit it can be right on one parity class at
most. Under product noise the blocks are independent, and the decoder fails with probability at
least `(1 - ∏ᵢ (1 - Sᵢ)) / 2`, where `Sᵢ` is the weight on block `i` of the lighter configuration of
each flipped pair. With `n` blocks of weight `Sᵢ ≥ s` this is `(1 - (1 - s)^n) / 2`: it grows
linearly in `n` while `n s` is small and saturates at `1/2`.

The proof is an induction on the blocks. Conditioning on block `j` (`sum_mul_sum_replace`), the
remaining blocks satisfy the hypothesis for every configuration of block `j`; the two members of
a flipped pair of block `j` see outcomes that differ by the flip, so one of them is wrong
(`pair_lower`).

Exclusive noise switches on at most one mechanism at each site. The configurations of a block `G`
that switch on `Y ⊆ G` are exchanged with those that switch on `G \ Y`. If both parts have at most
`k` mechanisms, both configurations have weight at least `r^k (1 - p)^k`, for rate `r` per mechanism
and total rate at most `p` per site. The number of sites of the circuit does not enter.

## Main definitions

* `ParityLower.toggle σ G c`: flip every site of `G` between no fault and its mechanism of `G`.
* `ParityLower.wt q c`: the product weight `∏ₛ q s (c s)` of a configuration.
* `ParityLower.pairMass σ q G`: the weight `S` of the lighter member of each flipped pair.
* `splitCount N k`: the number of splits of `N` faults into two parts of at most `k` faults.

## Main results

* `ParityLower.choicePath_toggle`: flipping changes the fault path by `G`.
* `ParityLower.parity_lower`: **the parity lower bound**.
* `ParityLower.splitCount_mul_le_pairMass`: the pair mass under exclusive noise.
* `Decoder.parity_le_failProb`: the parity lower bound for every decoder.
* `Decoder.rounds_le_failProb`: the same with equal blocks, `(1 - (1 - a)^n) / 2` with
  `a = splitCount N k · r^k (1 - p)^k`.
-/

open Finset

/-- The number of ordered splits of `N` faults into two parts of at most `k` faults each. It is
`C(N, k)` if `N = 2k`, and `2 C(N, k)` if `N = 2k - 1`. -/
def splitCount (N k : ℕ) : ℕ := ∑ j ∈ Icc (N - k) k, N.choose j

theorem splitCount_eq_card {α : Type*} (G : Finset α) (k : ℕ) :
    (G.powerset.filter fun Y => Y.card ≤ k ∧ G.card - Y.card ≤ k).card = splitCount G.card k := by
  classical
  rw [splitCount, card_eq_sum_card_fiberwise (f := card) (t := Icc (G.card - k) k) fun Y hY => ?_]
  · refine sum_congr rfl fun j hj => ?_
    rw [← card_powersetCard]
    congr 1
    ext Y
    simp only [mem_filter, mem_powerset, mem_powersetCard]
    have := mem_Icc.1 hj
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · exact fun h => ⟨⟨h.1, by omega, by omega⟩, h.2⟩
  · have := (mem_filter.1 hY).2
    exact mem_coe.2 (mem_Icc.2 (by omega))

/-- `splitCount N k` is at least `C(N, k)`, and at least `2 C(N, k)` if `N < 2k`. -/
theorem choose_le_splitCount {N k : ℕ} (h : N ≤ 2 * k) (hk : k ≤ N) :
    (if N < 2 * k then 2 else 1) * N.choose k ≤ splitCount N k := by
  split_ifs with h'
  · rw [two_mul]
    nth_rw 1 [← Nat.choose_symm hk]
    exact (sum_pair (f := N.choose) (by omega : N - k ≠ k)).symm.trans_le
      (sum_le_sum_of_subset fun j hj => by
        rcases mem_insert.1 hj with rfl | hj
        · exact mem_Icc.2 (by omega)
        · rw [mem_singleton.1 hj]
          exact mem_Icc.2 (by omega))
  · rw [one_mul]
    exact single_le_sum (f := N.choose) (fun _ _ => Nat.zero_le _) (mem_Icc.2 (by omega))

namespace ParityLower

section Toggle

variable {Loc Site : Type*} [Fintype Loc] [DecidableEq Loc] [Fintype Site] [DecidableEq Site]
variable {σ : Loc → Site}

omit [Fintype Loc] [DecidableEq Loc] [Fintype Site] in
theorem choiceOf_spec {G : Finset Loc} {s : Site} {g : Loc} (h : choiceOf σ G s = some g) :
    g ∈ G ∧ σ g = s := by
  by_cases hex : ∃ l ∈ G, σ l = s
  · simp only [choiceOf, hex, ↓reduceDIte, Option.some.injEq] at h
    subst h
    exact Classical.choose_spec hex
  · simp [choiceOf, hex] at h

variable (σ) in
/-- Flip every site of `G` between no fault and its mechanism of `G`; keep the other sites. -/
noncomputable def toggle (G : Finset Loc) (c : Site → Option Loc) (s : Site) : Option Loc :=
  match choiceOf σ G s with
  | none => c s
  | some g => if c s = none then some g else none

variable (σ) in
/-- The mechanisms of `G` switched on by the choice `c`. -/
def onSet (G : Finset Loc) (c : Site → Option Loc) : Finset Loc :=
  G.filter fun g => c (σ g) = some g

omit [Fintype Loc] [Fintype Site] [DecidableEq Site] in
theorem onSet_subset (G : Finset Loc) (c : Site → Option Loc) : onSet σ G c ⊆ G :=
  filter_subset _ _

omit [Fintype Loc] [DecidableEq Loc] [Fintype Site] in
theorem toggle_of_none {G : Finset Loc} {c : Site → Option Loc} {s : Site}
    (h : choiceOf σ G s = none) : toggle σ G c s = c s := by
  simp [toggle, h]

omit [Fintype Loc] [DecidableEq Loc] [Fintype Site] in
theorem toggle_of_some {G : Finset Loc} {c : Site → Option Loc} {s : Site} {g : Loc}
    (h : choiceOf σ G s = some g) :
    toggle σ G c s = if c s = none then some g else none := by
  simp [toggle, h]

omit [Fintype Loc] [DecidableEq Loc] [Fintype Site] in
theorem toggle_self {G : Finset Loc} (hG : Set.InjOn σ G) (c : Site → Option Loc) {g : Loc}
    (hg : g ∈ G) : toggle σ G c (σ g) = if c (σ g) = none then some g else none :=
  toggle_of_some (choiceOf_of_mem hG hg)

omit [Fintype Loc] [DecidableEq Loc] [Fintype Site] in
theorem toggle_of_not_mem {G : Finset Loc} {c : Site → Option Loc} {s : Site}
    (hs : s ∉ G.image σ) : toggle σ G c s = c s :=
  toggle_of_none (choiceOf_of_not_mem fun l hl h => hs (mem_image.2 ⟨l, hl, h⟩))

omit [Fintype Loc] [DecidableEq Loc] [Fintype Site] in
theorem isCol_toggle {G : Finset Loc} (hG : Set.InjOn σ G) (c : Site → Option Loc) :
    ∀ g ∈ G, toggle σ G c (σ g) = none ∨ toggle σ G c (σ g) = some g := by
  intro g hg
  rw [toggle_self hG c hg]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

omit [Fintype Loc] [Fintype Site] in
theorem onSet_toggle {G : Finset Loc} (hG : Set.InjOn σ G) {c : Site → Option Loc}
    (hc : ∀ g ∈ G, c (σ g) = none ∨ c (σ g) = some g) :
    onSet σ G (toggle σ G c) = G \ onSet σ G c := by
  ext g
  simp only [onSet, mem_filter, mem_sdiff]
  constructor
  · rintro ⟨hg, h⟩
    refine ⟨hg, fun ⟨_, h'⟩ => ?_⟩
    rw [toggle_self hG c hg, h'] at h
    simp at h
  · rintro ⟨hg, h⟩
    refine ⟨hg, ?_⟩
    rw [toggle_self hG c hg]
    rcases hc g hg with h0 | h0
    · simp [h0]
    · exact absurd ⟨hg, h0⟩ h

omit [Fintype Loc] [DecidableEq Loc] [Fintype Site] in
theorem toggle_toggle {G : Finset Loc} {c : Site → Option Loc}
    (hc : ∀ g ∈ G, c (σ g) = none ∨ c (σ g) = some g) :
    toggle σ G (toggle σ G c) = c := by
  funext s
  cases h : choiceOf σ G s with
  | none => rw [toggle_of_none h, toggle_of_none h]
  | some g =>
    obtain ⟨hg, rfl⟩ := choiceOf_spec h
    rw [toggle_of_some h, toggle_of_some h]
    rcases hc g hg with h0 | h0 <;> simp [h0]

omit [Fintype Site] in
/-- **Flipping the sites of `G` changes the fault path by `G`.** -/
theorem choicePath_toggle {G : Finset Loc} (hG : Set.InjOn σ G) {c : Site → Option Loc}
    (hc : ∀ g ∈ G, c (σ g) = none ∨ c (σ g) = some g) :
    choicePath σ (toggle σ G c) = symmDiff (choicePath σ c) G := by
  ext l
  rw [mem_choicePath, mem_symmDiff, mem_choicePath]
  cases h : choiceOf σ G (σ l) with
  | none =>
    rw [toggle_of_none h]
    have hl : l ∉ G := fun hl => by
      rw [choiceOf_of_mem hG hl] at h
      exact Option.some_ne_none l h
    tauto
  | some g =>
    obtain ⟨hg, hgl⟩ := choiceOf_spec h
    rw [toggle_of_some h]
    have key : l ∈ G ↔ g = l := ⟨fun hl => hG hg hl hgl, fun e => e ▸ hg⟩
    rw [key, ← hgl]
    rcases hc g hg with h0 | h0 <;> simp [h0]

/-! ### Weights -/

variable {r p : ℝ}

omit [DecidableEq Loc] [Fintype Site] in
theorem one_sub_le_siteProb_none (hq : ∀ s, ∑ l with σ l = s, r ≤ p) (s : Site) :
    1 - p ≤ siteProb σ (fun _ => r) s none := by
  simp only [siteProb]
  linarith [hq s]

/-- The product of the site probabilities over the sites outside `G`. -/
noncomputable def offProd (σ : Loc → Site) (r : ℝ) (G : Finset Loc) (c : Site → Option Loc) : ℝ :=
  ∏ s ∈ (G.image σ)ᶜ, siteProb σ (fun _ => r) s (c s)

omit [DecidableEq Loc] in
theorem offProd_toggle (G : Finset Loc) (c : Site → Option Loc) :
    offProd σ r G (toggle σ G c) = offProd σ r G c :=
  prod_congr rfl fun _ hs => by rw [toggle_of_not_mem (mem_compl.1 hs)]

omit [DecidableEq Loc] in
theorem offProd_nonneg (hr0 : 0 ≤ r) (hq1 : ∀ s, ∑ l with σ l = s, r ≤ 1) (G : Finset Loc)
    (c : Site → Option Loc) : 0 ≤ offProd σ r G c :=
  prod_nonneg fun s _ => siteProb_nonneg (fun _ => hr0) hq1 s _

omit [DecidableEq Loc] in
/-- The probability of a choice: the sites of `G`, times the other sites. -/
theorem prod_siteProb_eq {G : Finset Loc} (hG : Set.InjOn σ G) (c : Site → Option Loc) :
    ∏ s, siteProb σ (fun _ => r) s (c s) =
      (∏ g ∈ G, siteProb σ (fun _ => r) (σ g) (c (σ g))) * offProd σ r G c := by
  rw [offProd, ← prod_mul_prod_compl (G.image σ), prod_image hG]

omit [Fintype Site] in
/-- On the sites of `G`, a choice with `a` mechanisms of `G` switched on has probability at least
`r^a (1 - p)^(|G| - a)`. -/
theorem le_prod_col (hr0 : 0 ≤ r) (hp1 : p ≤ 1) (hq : ∀ s, ∑ l with σ l = s, r ≤ p)
    {G : Finset Loc} {c : Site → Option Loc}
    (hc : ∀ g ∈ G, c (σ g) = none ∨ c (σ g) = some g) :
    r ^ (onSet σ G c).card * (1 - p) ^ (G.card - (onSet σ G c).card) ≤
      ∏ g ∈ G, siteProb σ (fun _ => r) (σ g) (c (σ g)) := by
  rw [← prod_filter_mul_prod_filter_not G fun g => c (σ g) = some g]
  have hcard : (G.filter fun g => ¬ c (σ g) = some g).card = G.card - (onSet σ G c).card := by
    rw [onSet, ← card_filter_add_card_filter_not (s := G) fun g => c (σ g) = some g]
    omega
  have hon : ∏ g ∈ G with c (σ g) = some g, siteProb σ (fun _ => r) (σ g) (c (σ g)) =
      r ^ (onSet σ G c).card := by
    rw [onSet, ← prod_const]
    refine prod_congr rfl fun g hg => ?_
    rw [(mem_filter.1 hg).2]
    simp [siteProb]
  rw [hon]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr0 _)
  · rw [← hcard, ← prod_const]
    refine prod_le_prod₀ (fun _ _ => by linarith) fun g hg => ?_
    obtain ⟨hgG, hne⟩ := mem_filter.1 hg
    rcases hc g hgG with h0 | h0
    · rw [h0]; exact one_sub_le_siteProb_none hq _
    · exact absurd h0 hne

/-! ### Counting -/

omit [Fintype Loc] [Fintype Site] in
theorem choiceOf_of_subset {G Y : Finset Loc} (hG : Set.InjOn σ G) (hY : Y ⊆ G) {g : Loc}
    (hg : g ∈ G) : choiceOf σ Y (σ g) = if g ∈ Y then some g else none := by
  split_ifs with h
  · exact choiceOf_of_mem (hG.mono (coe_subset.2 hY)) h
  · exact choiceOf_of_not_mem fun l hl e => h (hG (hY hl) hg e ▸ hl)

/-- The choices that switch on exactly the mechanisms `Y ⊆ G` among the sites of `G` carry total
weight `1` off the sites of `G`. -/
theorem sum_pattern_offProd (G Y : Finset Loc) :
    ∑ c : Site → Option Loc,
        (if ∀ g ∈ G, c (σ g) = choiceOf σ Y (σ g) then offProd σ r G c else 0) = 1 := by
  set h : Site → Option Loc → ℝ := fun s o =>
    if s ∈ G.image σ then (if o = choiceOf σ Y s then 1 else 0) else siteProb σ (fun _ => r) s o
  have hprod : ∀ c : Site → Option Loc, ∏ s, h s (c s) =
      if ∀ g ∈ G, c (σ g) = choiceOf σ Y (σ g) then offProd σ r G c else 0 := by
    intro c
    rw [← prod_mul_prod_compl (G.image σ)]
    have h1 : ∏ s ∈ G.image σ, h s (c s) =
        ∏ s ∈ G.image σ, (if c s = choiceOf σ Y s then (1 : ℝ) else 0) :=
      prod_congr rfl fun s hs => by simp only [h, hs, ↓reduceIte]
    have h2 : ∏ s ∈ (G.image σ)ᶜ, h s (c s) = offProd σ r G c :=
      prod_congr rfl fun s hs => by simp only [h, mem_compl.1 hs, ↓reduceIte]
    rw [h1, h2, prod_boole]
    simp only [forall_mem_image, ite_mul, one_mul, zero_mul]
  simp_rw [← hprod]
  rw [← Fintype.piFinset_univ, ← prod_univ_sum]
  refine prod_eq_one fun s _ => ?_
  by_cases hs : s ∈ G.image σ
  · simp only [h, hs, ↓reduceIte, sum_ite_eq', mem_univ]
  · simp only [h, hs, ↓reduceIte]
    exact sum_siteProb s

/-- **Counting the choices.** For a set `𝒴` of subsets of `G`, the choices that switch on exactly
the mechanisms `Y` at the sites of `G` for some `Y ∈ 𝒴` carry total weight `|𝒴|` off the sites of
`G`. -/
theorem sum_offProd_eq_card {G : Finset Loc} (hG : Set.InjOn σ G) {𝒴 : Finset (Finset Loc)}
    (h𝒴 : ∀ Y ∈ 𝒴, Y ⊆ G) :
    ∑ c with (∀ g ∈ G, c (σ g) = none ∨ c (σ g) = some g) ∧ onSet σ G c ∈ 𝒴,
      offProd σ r G c = (𝒴.card : ℝ) := by
  rw [← sum_fiberwise_of_maps_to (g := onSet σ G) (t := 𝒴) fun c hc => (mem_filter.1 hc).2.2,
    cast_card]
  refine sum_congr rfl fun Y hY => ?_
  have hYG := h𝒴 Y hY
  rw [← sum_pattern_offProd (σ := σ) (r := r) G Y, filter_filter, ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext c
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨⟨hc, _⟩, rfl⟩ g hg
    rw [choiceOf_of_subset hG (onSet_subset G c) hg]
    by_cases h : c (σ g) = some g
    · have hm : g ∈ onSet σ G c := mem_filter.2 ⟨hg, h⟩
      simp only [hm, ↓reduceIte, h]
    · have hm : g ∉ onSet σ G c := fun h' => h (mem_filter.1 h').2
      simp only [hm, ↓reduceIte]
      exact (hc g hg).resolve_right h
  · intro hc
    have hc' : ∀ g ∈ G, c (σ g) = if g ∈ Y then some g else none := fun g hg => by
      rw [hc g hg, choiceOf_of_subset hG hYG hg]
    have hon : onSet σ G c = Y := by
      ext g
      simp only [onSet, mem_filter]
      constructor
      · rintro ⟨hg, h⟩
        rw [hc' g hg] at h
        by_contra hgY
        simp [hgY] at h
      · intro hgY
        exact ⟨hYG hgY, by rw [hc' g (hYG hgY)]; simp only [hgY, ↓reduceIte]⟩
    refine ⟨⟨fun g hg => ?_, hon ▸ hY⟩, hon⟩
    rw [hc' g hg]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl

end Toggle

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
most `p ≤ 1` per site, the pair mass of a block `G` at distinct sites is at least `r^k (1 - p)^k`
times the number of splits of `G` into two parts of at most `k` mechanisms. -/
theorem splitCount_mul_le_pairMass {G : Finset Loc} (hG : Set.InjOn σ G) (k : ℕ) {r p : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : ∀ s, ∑ l with σ l = s, r ≤ p) :
    (splitCount G.card k : ℝ) * (r ^ k * (1 - p) ^ k) ≤ pairMass σ (siteProb σ fun _ => r) G := by
  have hq1 : ∀ s, ∑ l with σ l = s, r ≤ 1 := fun s => (hq s).trans hp1
  have h1p : 0 ≤ 1 - p := by linarith
  set q := siteProb σ fun _ => r
  have hwt0 : ∀ c, 0 ≤ wt q c := wt_nonneg fun s a => siteProb_nonneg (fun _ => hr0) hq1 s a
  have hlow : ∀ c, IsCol σ G c → (onSet σ G c).card ≤ k → G.card - (onSet σ G c).card ≤ k →
      r ^ k * (1 - p) ^ k * offProd σ r G c ≤ wt q c := by
    intro c hc h1 h2
    rw [wt, prod_siteProb_eq hG]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (le_prod_col hr0 hp1 hq hc))
      (offProd_nonneg hr0 hq1 G c)
    exact mul_le_mul (pow_le_pow_of_le_one hr0 hr1 h1) (pow_le_pow_of_le_one h1p (by linarith) h2)
      (pow_nonneg h1p _) (pow_nonneg hr0 _)
  rw [← splitCount_eq_card, ← sum_offProd_eq_card (r := r) hG fun Y hY =>
    mem_powerset.1 (mem_filter.1 hY).1, sum_mul]
  refine (sum_le_sum fun c hc => ?_).trans (sum_le_sum_of_subset_of_nonneg
    (fun c hc => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hc).2.1⟩)
    fun c _ _ => le_min (hwt0 c) (hwt0 _))
  obtain ⟨hcol, hY⟩ := (mem_filter.1 hc).2
  obtain ⟨-, h1, h2⟩ := mem_filter.1 hY
  have hcard := card_le_card (onSet_subset (σ := σ) G c)
  rw [mul_comm]
  refine le_min (hlow c hcol h1 h2) ?_
  rw [← offProd_toggle]
  refine hlow _ (isCol_toggle hG c) ?_ ?_ <;>
    rw [onSet_toggle hG hcol, card_sdiff_of_subset (onSet_subset G c)]
  · exact h2
  · omega

end ParityLower

namespace Decoder

open Matrix ParityLower

variable {D O Loc Site : Type*} [Fintype D] [Fintype O] [Fintype Loc] [DecidableEq Loc]
  [Fintype Site] [DecidableEq Site] {P : DistProblem D O Loc} {σ : Loc → Site} {ι : Type*}

/-- **The parity lower bound for every decoder.** Let the blocks `G i`, `i ∈ 𝓑`, be sets of
mechanisms without syndrome at pairwise disjoint sites, all flipping the observables by the same
`v ≠ 0`. Under exclusive noise with rate `r` per mechanism and total rate at most `1` per site,
every decoder fails with probability at least `(1 - ∏ᵢ (1 - Sᵢ)) / 2`, where `Sᵢ` is the pair mass
of block `i`. -/
theorem parity_le_failProb (dec : Decoder P) (G : ι → Finset Loc) (𝓑 : Finset ι)
    (hinj : ∀ i ∈ 𝓑, Set.InjOn σ (G i))
    (hdisj : ∀ i ∈ 𝓑, ∀ j ∈ 𝓑, i ≠ j → Disjoint ((G i).image σ) ((G j).image σ))
    {v : O → F2} (hv : v ≠ 0) (hH : ∀ i ∈ 𝓑, P.H *ᵥ F2.indicator (G i) = 0)
    (hL : ∀ i ∈ 𝓑, P.L *ᵥ F2.indicator (G i) = v) {r : ℝ} (hr0 : 0 ≤ r)
    (hq1 : ∀ s, ∑ l with σ l = s, r ≤ 1) :
    (1 - ∏ i ∈ 𝓑, (1 - pairMass σ (siteProb σ fun _ => r) (G i))) / 2 ≤
      dec.failProb (exclusiveWeight σ fun _ => r) := by
  classical
  set y : (Site → Option Loc) → (D → F2) × (O → F2) := fun c =>
    (P.H *ᵥ dec.residual (F2.indicator (choicePath σ c)),
      P.L *ᵥ dec.residual (F2.indicator (choicePath σ c))) with hy
  have hpar : ∀ i ∈ 𝓑, ∀ c, IsCol σ (G i) c → y (toggle σ (G i) c) = y c + (0, v) := by
    intro i hi c hc
    simp only [hy, choicePath_toggle (hinj i hi) hc, F2.indicator_symmDiff,
      dec.residual_add _ (hH i hi), mulVec_add, hH i hi, hL i hi, Prod.mk_add_mk]
  refine (parity_lower (siteProb σ fun _ => r) (fun s a => siteProb_nonneg (fun _ => hr0) hq1 s a)
    (fun s => sum_siteProb s) G (· + (0, v)) 𝓑 hinj hdisj y hpar 0 (by simpa using hv)).trans_eq ?_
  rw [failProb, sum_exclusiveWeight fun E => dec.Fails (F2.indicator E)]
  refine sum_congr rfl fun c _ => ?_
  have hiff : y c ≠ 0 ↔ dec.Fails (F2.indicator (choicePath σ c)) := by
    simp only [hy, Fails, ne_eq, Prod.mk_eq_zero]
  simp only [hiff, wt, mul_ite, mul_one, mul_zero]

/-- **The parity lower bound with equal blocks.** If every block `G i`, `i ∈ 𝓑`, has `N`
mechanisms, then every decoder fails with probability at least `(1 - (1 - a)^|𝓑|) / 2` with
`a = splitCount N k · r^k (1 - p)^k`, for every `k`. With one block per round, this grows linearly
in the number of rounds as long as it is small. -/
theorem rounds_le_failProb (dec : Decoder P) (G : ι → Finset Loc) (𝓑 : Finset ι)
    (hinj : ∀ i ∈ 𝓑, Set.InjOn σ (G i))
    (hdisj : ∀ i ∈ 𝓑, ∀ j ∈ 𝓑, i ≠ j → Disjoint ((G i).image σ) ((G j).image σ))
    {v : O → F2} (hv : v ≠ 0) (hH : ∀ i ∈ 𝓑, P.H *ᵥ F2.indicator (G i) = 0)
    (hL : ∀ i ∈ 𝓑, P.L *ᵥ F2.indicator (G i) = v) {N : ℕ} (hN : ∀ i ∈ 𝓑, (G i).card = N) (k : ℕ)
    {r p : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq : ∀ s, ∑ l with σ l = s, r ≤ p) :
    (1 - (1 - (splitCount N k : ℝ) * (r ^ k * (1 - p) ^ k)) ^ 𝓑.card) / 2 ≤
      dec.failProb (exclusiveWeight σ fun _ => r) := by
  have hq1 : ∀ s, ∑ l with σ l = s, r ≤ 1 := fun s => (hq s).trans hp1
  refine le_trans ?_ (dec.parity_le_failProb G 𝓑 hinj hdisj hv hH hL hr0 hq1)
  have hprod : ∏ i ∈ 𝓑, (1 - pairMass σ (siteProb σ fun _ => r) (G i)) ≤
      (1 - (splitCount N k : ℝ) * (r ^ k * (1 - p) ^ k)) ^ 𝓑.card := by
    rw [← prod_const]
    refine Finset.prod_le_prod₀ (fun i _ => ?_) fun i hi => ?_
    · have := pairMass_le_one (σ := σ) (fun s a => siteProb_nonneg (fun _ => hr0) hq1 s a)
        (fun s => sum_siteProb s) (G i)
      linarith
    · have h := splitCount_mul_le_pairMass (hinj i hi) k hr0 hr1 hp0 hp1 hq
      rw [hN i hi] at h
      linarith
  linarith

end Decoder
