/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.LevelReduction

/-!
# Level reduction with two classes of locations

In magic-state injection through a tower of encodings, the locations of every level fall into two
classes. *Ordinary* locations (Clifford operations, preparations, measurements) are simulated
by extended rectangles that correct one fault, so their rate improves from `q` to `c q²` at every
level (Gottesman, Theorem 10.4 and Section 14.3). *Resource* locations (the injected magic state
and the decoding of its qubit) are not protected: a single fault in their extended rectangle
spoils them, so their rate does not improve, it grows by the rates of the ordinary locations of
the unencoding gadget, `ε ↦ ε + a q` (Knill, quant-ph/0402171; Aliferis–Gottesman–Preskill,
quant-ph/0504218, §7, for the injection of magic states into a concatenated code).

This file carries the threshold argument of `FTQCLean.FT.Threshold.Threshold` over to two
classes:

* `Magic.LevelReduces₂`: the two-class form of `LevelReduces`.
* `Magic.truncBad₂`: truncated extended rectangles with a threshold depending on the location
  (one fault tolerated at an ordinary location, none at a resource location), and their disjoint
  malignant witnesses (`Magic.exists_disjoint_witness_truncBad₂`), as in Gottesman, Lemma 14.5
  and Procedure 14.1, with `t` depending on the location.
* `Magic.levelReduces₂_ofExRec`: the rates after one level: `C(A, 2) q²` at ordinary locations
  whose extended rectangle has at most `A` ordinary locations and no resource location, and
  `ε + a q` at resource locations whose extended rectangle has at most one resource location and
  at most `a` ordinary ones (the product bound of Gottesman, Definition 14.1, through
  `LevelReduction.reduce`).
* `Magic.exists_advNoise_zero_of_levelReduces₂`: iteration over `l` levels from the rate `p`:
  ordinary rate `p (c p)^(2^l - 1)` and resource rate `ε₀ + 2 a p` when `c p ≤ 1/2`
  (Gottesman, eqs. (14.55)–(14.57) for the ordinary class; a geometric series for the resource
  class).
* `Magic.totalVariationDistance_out_ideal_le_of_levelReduces₂`: the accuracy of the level `l`
  simulation, with resource rate `(1 + 2 a) p` (the injection constant).

## Modelling choice

The two classes are given by Boolean predicates on the locations of every level (`true` for a
resource). The hypotheses on extended rectangles (no resource location inside the extended
rectangle of an ordinary location, at most one inside that of a resource location) are what a
tower must provide.
-/

open Finset

namespace FTQCLean.Tower.Magic

variable {Loc Loc₁ Loc₀ Out : Type*} [Fintype Out]

/-- The rate bound of a location in two classes: `ε` at resource locations (class `true`) and
`q` at ordinary ones. -/
def classRate (cls : Loc → Bool) (q ε : ℝ) (L : Loc) : ℝ := if cls L then ε else q

theorem classRate_mono {cls : Loc → Bool} {q ε q' ε' : ℝ} (hq : q ≤ q') (hε : ε ≤ ε') (L : Loc) :
    classRate cls q ε L ≤ classRate cls q' ε' L := by
  unfold classRate
  split_ifs <;> assumption

/-- Two-class level reduction: adversarial local stochastic noise on `N₁` with rates at most `q`
at ordinary and `ε` at resource locations is simulated by adversarial local stochastic noise on
`N₀` with rates at most `q'` and `ε'`, with the same hidden variable and the same outcome
distribution (the two-class form of the conclusion of Gottesman, Theorem 14.6). -/
def LevelReduces₂ [DecidableEq Loc₁] [DecidableEq Loc₀] (I : Type*) [Fintype I]
    (N₁ : NoisyCircuit Loc₁ Out) (N₀ : NoisyCircuit Loc₀ Out) (cls₁ : Loc₁ → Bool)
    (cls₀ : Loc₀ → Bool) (q ε q' ε' : ℝ) : Prop :=
  ∀ ν : AdvNoise N₁ I, (∀ l, ν.rate l ≤ classRate cls₁ q ε l) →
    ∃ ν' : AdvNoise N₀ I, ν'.out = ν.out ∧ ∀ L, ν'.rate L ≤ classRate cls₀ q' ε' L

/-! ### Truncated extended rectangles with a threshold per location -/

section Truncation

variable [DecidableEq Loc₁] [DecidableEq Loc₀]

/-- The locations of `N₀` whose truncated extended rectangle is bad, for the fault path `Φ`, the
extended rectangles `E L`, the number `t L` of faults tolerated at `L`, and the locations listed
in time order. Going backwards in time, the extended rectangle of `L` loses the locations of the
extended rectangles of later bad locations, and `L` is bad if at least `t L + 1` faults remain
(Gottesman, Procedure 14.1, with a threshold depending on the location). -/
def truncBad₂ (E : Loc₀ → Finset Loc₁) (t : Loc₀ → ℕ) : List Loc₀ → Finset Loc₁ → Finset Loc₀
  | [], _ => ∅
  | L :: l, Φ =>
    if t L + 1 ≤ #(Φ ∩ (E L \ (truncBad₂ E t l Φ).biUnion E)) then insert L (truncBad₂ E t l Φ)
    else truncBad₂ E t l Φ

theorem truncBad₂_subset (E : Loc₀ → Finset Loc₁) (t : Loc₀ → ℕ) (l : List Loc₀)
    (Φ : Finset Loc₁) : truncBad₂ E t l Φ ⊆ l.toFinset := by
  induction l with
  | nil => simp [truncBad₂]
  | cons L l ih =>
    simp only [truncBad₂, List.toFinset_cons]
    split_ifs
    · exact insert_subset_insert _ ih
    · exact ih.trans (subset_insert _ _)

/-- Without faults no truncated extended rectangle is bad. -/
theorem truncBad₂_empty (E : Loc₀ → Finset Loc₁) (t : Loc₀ → ℕ) (l : List Loc₀) :
    truncBad₂ E t l ∅ = ∅ := by
  induction l with
  | nil => rfl
  | cons L l ih => simp [truncBad₂, ih]

/-- The bad truncated extended rectangles have pairwise disjoint witnesses: sets of `t L + 1`
faults of the fault path, each inside the extended rectangle of its location (Gottesman,
Lemma 14.5 and Procedure 14.1). -/
theorem exists_disjoint_witness_truncBad₂ (E : Loc₀ → Finset Loc₁) (t : Loc₀ → ℕ)
    (l : List Loc₀) (hl : l.Nodup) (Φ : Finset Loc₁) : ∃ g : Loc₀ → Finset Loc₁,
      (∀ L ∈ truncBad₂ E t l Φ, g L ∈ (E L).powersetCard (t L + 1) ∧ g L ⊆ Φ) ∧
        ∀ L ∈ truncBad₂ E t l Φ, ∀ L' ∈ truncBad₂ E t l Φ, L ≠ L' →
          Disjoint (g L) (g L') := by
  induction l with
  | nil => exact ⟨fun _ => ∅, by simp [truncBad₂], by simp [truncBad₂]⟩
  | cons L l ih =>
    obtain ⟨hL, hl'⟩ := List.nodup_cons.mp hl
    obtain ⟨g, hg, hd⟩ := ih hl'
    have hLB : L ∉ truncBad₂ E t l Φ := fun h => hL (by simpa using truncBad₂_subset E t l Φ h)
    have hne' : ∀ L' ∈ truncBad₂ E t l Φ, L' ≠ L := fun L' hL' h => hLB (by rw [← h]; exact hL')
    simp only [truncBad₂]
    split_ifs with hbad
    · obtain ⟨w, hw, hwc⟩ := exists_subset_card_eq hbad
      refine ⟨Function.update g L w, fun L' hL' => ?_, fun L₁ h₁ L₂ h₂ hne => ?_⟩
      · rcases mem_insert.mp hL' with e | hL'
        · rw [e, Function.update_self]
          refine ⟨mem_powersetCard.mpr ⟨fun x hx => ?_, hwc⟩, fun x hx => (mem_inter.mp (hw hx)).1⟩
          exact (mem_sdiff.mp (mem_inter.mp (hw hx)).2).1
        · rw [Function.update_of_ne (hne' _ hL')]
          exact hg L' hL'
      · have key : ∀ L' ∈ truncBad₂ E t l Φ, Disjoint w (g L') := fun L' hL' => by
          refine disjoint_left.mpr fun x hxw hxg => ?_
          have h1 := (mem_sdiff.mp (mem_inter.mp (hw hxw)).2).2
          exact h1 (mem_biUnion.mpr ⟨L', hL', (mem_powersetCard.mp (hg L' hL').1).1 hxg⟩)
        rcases mem_insert.mp h₁ with e₁ | h₁' <;> rcases mem_insert.mp h₂ with e₂ | h₂'
        · exact absurd (e₁.trans e₂.symm) hne
        · rw [e₁, Function.update_self, Function.update_of_ne (hne' _ h₂')]
          exact key _ h₂'
        · rw [e₂, Function.update_self, Function.update_of_ne (hne' _ h₁')]
          exact (key _ h₁').symm
        · rw [Function.update_of_ne (hne' _ h₁'), Function.update_of_ne (hne' _ h₂')]
          exact hd L₁ h₁' L₂ h₂' hne
    · exact ⟨g, hg, hd⟩

variable {N₁ : NoisyCircuit Loc₁ Out} {N₀ : NoisyCircuit Loc₀ Out}

/-- **Level reduction by extended rectangles with a threshold per location**: the malignant sets
of `L` are the sets of `t L + 1` locations of its extended rectangle. -/
def levelReductionOfExRec₂ (E : Loc₀ → Finset Loc₁) (t : Loc₀ → ℕ) (l : List Loc₀)
    (hl : l.Nodup)
    (sim : ∀ {Φ : Finset Loc₁} (r : N₁.Real Φ), ∃ r' : N₀.Real (truncBad₂ E t l Φ),
      N₀.out r' = N₁.out r) : LevelReduction N₁ N₀ where
  bad := truncBad₂ E t l
  malignant L := (E L).powersetCard (t L + 1)
  sim := sim
  exists_disjoint_witness Φ := by
    obtain ⟨g, hg, hd⟩ := exists_disjoint_witness_truncBad₂ E t l hl Φ
    exact ⟨g, hg, hd⟩

omit [DecidableEq Loc₁] in
/-- The rate of a location with threshold `0`: the sum of the rates of its extended rectangle. -/
theorem sum_powersetCard_one_prod (s : Finset Loc₁) (p : Loc₁ → ℝ) :
    ∑ S ∈ s.powersetCard 1, ∏ l ∈ S, p l = ∑ l ∈ s, p l := by
  rw [powersetCard_one, sum_map]
  simp

omit [DecidableEq Loc₁] in
/-- The rate of a location with threshold `1` whose extended rectangle has at most `A` locations,
each of rate at most `q`: at most `C(A, 2) q²` (Gottesman, eq. (14.54)). -/
theorem sum_powersetCard_two_prod_le {s : Finset Loc₁} {p : Loc₁ → ℝ} {q : ℝ} {A : ℕ}
    (hp0 : ∀ l ∈ s, 0 ≤ p l) (hp : ∀ l ∈ s, p l ≤ q) (hA : #s ≤ A) :
    ∑ S ∈ s.powersetCard 2, ∏ l ∈ S, p l ≤ A.choose 2 * q ^ 2 := by
  have hq : ∀ l ∈ s, 0 ≤ q := fun l hl => (hp0 l hl).trans (hp l hl)
  calc ∑ S ∈ s.powersetCard 2, ∏ l ∈ S, p l ≤ ∑ _S ∈ s.powersetCard 2, q ^ 2 := by
        refine sum_le_sum fun S hS => ?_
        obtain ⟨hSs, hSc⟩ := mem_powersetCard.mp hS
        calc ∏ l ∈ S, p l ≤ ∏ _l ∈ S, q :=
              prod_le_prod₀ (fun l hl => hp0 l (hSs hl)) fun l hl => hp l (hSs hl)
          _ = q ^ 2 := by rw [prod_const, hSc]
    _ = (#s).choose 2 * q ^ 2 := by rw [sum_const, card_powersetCard, nsmul_eq_mul]
    _ ≤ A.choose 2 * q ^ 2 := by
        rcases s.eq_empty_or_nonempty with h | ⟨l, hl⟩
        · simp only [h, card_empty, Nat.choose_zero_succ, Nat.cast_zero, zero_mul]
          positivity
        · have := hq l hl
          gcongr

omit [DecidableEq Loc₁] in
/-- The rate of a resource location whose extended rectangle has at most one resource location
(rate at most `ε`) and at most `a` ordinary ones (rate at most `q`): at most `ε + a q`. -/
theorem sum_le_of_classRate {cls₁ : Loc₁ → Bool} {s : Finset Loc₁} {p : Loc₁ → ℝ} {q ε : ℝ}
    {a : ℕ} (hq : 0 ≤ q) (hε : 0 ≤ ε) (hp : ∀ l ∈ s, p l ≤ classRate cls₁ q ε l)
    (hres : #(s.filter fun l => cls₁ l = true) ≤ 1)
    (hord : #(s.filter fun l => cls₁ l = false) ≤ a) :
    ∑ l ∈ s, p l ≤ ε + a * q := by
  rw [← sum_filter_add_sum_filter_not s fun l => cls₁ l = true]
  have h1 : ∑ l ∈ s.filter (fun l => cls₁ l = true), p l ≤ ε :=
    calc ∑ l ∈ s.filter (fun l => cls₁ l = true), p l
        ≤ ∑ _l ∈ s.filter (fun l => cls₁ l = true), ε := by
          refine sum_le_sum fun l hl => ?_
          obtain ⟨hls, hlc⟩ := mem_filter.mp hl
          simpa [classRate, hlc] using hp l hls
      _ = #(s.filter fun l => cls₁ l = true) * ε := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 1 * ε := by gcongr; exact_mod_cast hres
      _ = ε := one_mul ε
  have h2 : ∑ l ∈ s.filter (fun l => ¬ cls₁ l = true), p l ≤ a * q :=
    calc ∑ l ∈ s.filter (fun l => ¬ cls₁ l = true), p l
        ≤ ∑ _l ∈ s.filter (fun l => ¬ cls₁ l = true), q := by
          refine sum_le_sum fun l hl => ?_
          obtain ⟨hls, hlc⟩ := mem_filter.mp hl
          simpa [classRate, hlc] using hp l hls
      _ = #(s.filter fun l => ¬ cls₁ l = true) * q := by rw [sum_const, nsmul_eq_mul]
      _ ≤ a * q := by
          gcongr
          exact_mod_cast (card_le_card fun l hl => by simpa using hl).trans hord
  linarith

/-- **One level of two-class reduction** (Gottesman, Theorem 14.6 with Lemma 14.5, two
classes). Let the extended rectangles `E L` of `N₀`, listed in time order without repetition,
tolerate one fault at ordinary locations and none at resource locations, and let `N₁` confined
to a fault path be simulated by `N₀` confined to the bad truncated extended rectangles. If the
extended rectangle of every ordinary location has at most `A` locations, all ordinary, and that
of every resource location has at most one resource location and at most `a` ordinary ones, then
rates `q` (ordinary) and `ε` (resource) become `C(A, 2) q²` and `ε + a q`. -/
theorem levelReduces₂_ofExRec {I : Type*} [Fintype I] [Finite Loc₁] {cls₁ : Loc₁ → Bool}
    {cls₀ : Loc₀ → Bool} (E : Loc₀ → Finset Loc₁) (l : List Loc₀) (hl : l.Nodup)
    (sim : ∀ {Φ : Finset Loc₁} (r : N₁.Real Φ),
      ∃ r' : N₀.Real (truncBad₂ E (fun L => if cls₀ L then 0 else 1) l Φ), N₀.out r' = N₁.out r)
    {A a : ℕ} (hord : ∀ L, cls₀ L = false → #(E L) ≤ A ∧ ∀ x ∈ E L, cls₁ x = false)
    (hres : ∀ L, cls₀ L = true → #((E L).filter fun x => cls₁ x = true) ≤ 1 ∧
      #((E L).filter fun x => cls₁ x = false) ≤ a)
    {q ε : ℝ} (hq : 0 ≤ q) (hε : 0 ≤ ε) :
    LevelReduces₂ I N₁ N₀ cls₁ cls₀ q ε (A.choose 2 * q ^ 2) (ε + a * q) := by
  intro ν hν
  set R := levelReductionOfExRec₂ E (fun L => if cls₀ L then 0 else 1) l hl sim
  refine ⟨R.reduce ν, R.reduce_out ν, fun L => ?_⟩
  rw [LevelReduction.reduce_rate]
  change ∑ S ∈ (E L).powersetCard ((if cls₀ L then 0 else 1) + 1), ∏ x ∈ S, ν.rate x ≤ _
  unfold classRate
  cases hL : cls₀ L
  · obtain ⟨hA, hcls⟩ := hord L hL
    simp only [Bool.false_eq_true, ite_false]
    refine sum_powersetCard_two_prod_le (fun x _ => ν.rate_nonneg x) (fun x hx => ?_) hA
    simpa [classRate, hcls x hx] using hν x
  · obtain ⟨h1, h2⟩ := hres L hL
    simp only [ite_true, zero_add]
    rw [sum_powersetCard_one_prod]
    exact sum_le_of_classRate hq hε (fun x _ => hν x) h1 h2

end Truncation

/-! ### Iteration over the levels of a tower -/

section Iteration

variable {Loc : ℕ → Type*} [∀ k, DecidableEq (Loc k)] {I : Type*} [Fintype I]

private theorem pow_two_pow_sub_one (c p : ℝ) (l : ℕ) :
    c * p ^ 2 * (c * (c * p ^ 2)) ^ (2 ^ l - 1) = p * (c * p) ^ (2 ^ (l + 1) - 1) := by
  have h : 2 ^ (l + 1) - 1 = 2 * (2 ^ l - 1) + 1 := by
    have := Nat.one_le_two_pow (n := l)
    rw [pow_succ]
    omega
  rw [h, show c * (c * p ^ 2) = (c * p) ^ 2 by ring, ← pow_mul, pow_succ (c * p)]
  ring

/-- **Iterated two-class level reduction.** Let every level of a tower reduce rates `q ≤ P`
(ordinary) and `ε ≤ E` (resource) to `c q²` and `ε + a q`. Start at the level `l` with rates at
most `p` (ordinary) and `ε₀` (resource), where `c p ≤ 1/2` and `ε₀ + 2 a p ≤ E`. Then the noise is
simulated on the level `0` with ordinary rate `p (c p)^(2^l - 1)` (Gottesman, eqs. (14.55)–(14.57),
`t = 1`) and resource rate `ε₀ + 2 a p`: the ordinary rates of successive levels at least halve,
so the resource rate grows by at most `a (p + p/2 + p/4 + …) ≤ 2 a p`. -/
theorem exists_advNoise_zero_of_levelReduces₂ (N : ∀ k, NoisyCircuit (Loc k) Out)
    (cls : ∀ k, Loc k → Bool) {c a P E : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a)
    (hred : ∀ k q ε, 0 ≤ q → q ≤ P → 0 ≤ ε → ε ≤ E →
      LevelReduces₂ I (N (k + 1)) (N k) (cls (k + 1)) (cls k) q ε (c * q ^ 2) (ε + a * q)) :
    ∀ (l : ℕ) {p ε₀ : ℝ}, 0 ≤ p → p ≤ P → c * p ≤ 1 / 2 → 0 ≤ ε₀ → ε₀ + 2 * a * p ≤ E →
      ∀ ν : AdvNoise (N l) I, (∀ L, ν.rate L ≤ classRate (cls l) p ε₀ L) →
        ∃ ν₀ : AdvNoise (N 0) I, ν₀.out = ν.out ∧
          ∀ L, ν₀.rate L ≤ classRate (cls 0) (p * (c * p) ^ (2 ^ l - 1)) (ε₀ + 2 * a * p) L := by
  intro l
  induction l with
  | zero =>
    intro p ε₀ hp _ _ _ _ ν hν
    refine ⟨ν, rfl, fun L => (hν L).trans (classRate_mono (by simp) ?_ L)⟩
    nlinarith [mul_nonneg ha hp]
  | succ l ih =>
    intro p ε₀ hp hpP hcp hε₀ hE ν hν
    have hap : 0 ≤ a * p := mul_nonneg ha hp
    have hcp0 : 0 ≤ c * p := mul_nonneg hc hp
    obtain ⟨ν', hout', hrate'⟩ := hred l p ε₀ hp hpP hε₀ (by linarith) ν hν
    have hp' : 0 ≤ c * p ^ 2 := mul_nonneg hc (sq_nonneg p)
    have hp'p : c * p ^ 2 ≤ p / 2 := by nlinarith
    have hacp : 2 * a * (c * p ^ 2) ≤ a * p := by nlinarith
    obtain ⟨ν₀, hout₀, hrate₀⟩ := ih hp' (by linarith) (by nlinarith) (by linarith)
      (by linarith) ν' hrate'
    refine ⟨ν₀, hout₀.trans hout', fun L => (hrate₀ L).trans (classRate_mono ?_ ?_ L)⟩
    · rw [pow_two_pow_sub_one]
    · linarith

/-- **The accuracy of a two-class tower** (Gottesman, Theorem 10.4 and eq. (14.59), with
injected resources). Under the hypotheses of `exists_advNoise_zero_of_levelReduces₂`, noise of
rate at most `p` everywhere on the level `l` gives an outcome distribution within
`R (1 + 2 a) p + T p (c p)^(2^l - 1)` of the ideal one of the level `0`, where `R` and `T` count
the resource and ordinary locations of the level `0`. The first term does not decay with `l`: it
is the injection error, to be removed by distillation. -/
theorem totalVariationDistance_out_ideal_le_of_levelReduces₂ [Fintype (Loc 0)]
    (N : ∀ k, NoisyCircuit (Loc k) Out) (cls : ∀ k, Loc k → Bool) {c a P E : ℝ} (hc : 0 ≤ c)
    (ha : 0 ≤ a)
    (hred : ∀ k q ε, 0 ≤ q → q ≤ P → 0 ≤ ε → ε ≤ E →
      LevelReduces₂ I (N (k + 1)) (N k) (cls (k + 1)) (cls k) q ε (c * q ^ 2) (ε + a * q))
    {p : ℝ} (hp : 0 ≤ p) (hpP : p ≤ P) (hcp : c * p ≤ 1 / 2) (hE : (1 + 2 * a) * p ≤ E)
    (l : ℕ) (ν : AdvNoise (N l) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (N 0).ideal ≤
      #(univ.filter fun L => cls 0 L = true) * ((1 + 2 * a) * p) +
        #(univ.filter fun L => cls 0 L = false) * (p * (c * p) ^ (2 ^ l - 1)) := by
  obtain ⟨ν₀, hout₀, hrate₀⟩ := exists_advNoise_zero_of_levelReduces₂ N cls hc ha hred l hp hpP
    hcp hp (by linarith) ν fun L => (hν L).trans_eq (by unfold classRate; split_ifs <;> rfl)
  rw [← hout₀]
  refine ν₀.totalVariationDistance_out_ideal_le_sum_rate.trans ?_
  refine (sum_le_sum fun L _ => hrate₀ L).trans_eq ?_
  unfold classRate
  rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hf : (univ.filter fun L => ¬ cls 0 L = true) = univ.filter fun L => cls 0 L = false := by
    ext L
    simp
  rw [hf]
  ring

end Iteration

end FTQCLean.Tower.Magic
