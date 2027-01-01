/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Reduction.LevelReduction

/-!
# Partial circuit reduction and δ-reducibility

In fault-tolerant quantum computation with quantum LDPC codes, error-correction decoders can fail
with a small nonzero probability `δ`, outside which the residual errors obey a local stochastic
error model. Tamiya, Koashi, and Yamasaki (arXiv:2411.03683v2, Appendix A) introduce **partial
circuit reduction** to handle correlations between subcircuits and the rest of a circuit without
losing local stochasticity.

This file formalizes their framework on top of `FTQCLean.FT.Noise.Models.LocalStochastic`,
`FTQCLean.FT.Threshold.Noise.NoisyCircuit`, and `FTQCLean.FT.Threshold.Reduction.LevelReduction`:

* **Incomplete circuits** (`IncompleteCircuit Loc Sem`, Definition 12): circuits with open inputs
  and outputs whose realizations confined to a fault path `Φ : Finset Loc` carry a semantic value
  in an arbitrary type `Sem` (e.g., quantum channels, superoperators, or classical outcome
  distributions `Out → ℝ`). Every closed `NoisyCircuit Loc Out` embeds via
  `NoisyCircuit.toIncompleteCircuit`.
* **Circuit `δ`-reducibility** (`DeltaReduction C C' p q δ` and `DeltaReduces C C' p q δ`,
  Definition 13): a failure flag `flag : Finset Loc → Bool` (`m ∈ {0, 1}`) and a fault-path map
  `mapPath : Finset Loc → Finset Loc'` such that:
  1. on every normal fault path (`flag Φ = false`), each realization of `C` confined to `Φ` has
     the same semantics as a realization of `C'` confined to `mapPath Φ`;
  2. for every local stochastic fault-path distribution `w` with rates `p`, the failure event
     `flag Φ = true` has probability at most `δ`, and for every `S' : Finset Loc'` the joint
     normal-and-faulty probability `∑_{flag Φ = false, S' ⊆ mapPath Φ} w Φ` is at most
     `∏ l' ∈ S', q l'`.
* **Transitive rule** (`DeltaReduction.trans`, `DeltaReduces.trans`, `DeltaReduces.chain`,
  Lemma 14): `δ`-reducibility and `δ'`-reducibility compose to `(δ + δ')`-reducibility, and a
  finite sequence of `L` reductions composes to a `(∑_{m < L} δ m)`-reduction.
* **Extension rule** (`DeltaReduction.extend_of_sim`, `DeltaReduction.extend`,
  `DeltaReduces.extend`, `DeltaReduces.extend_left`, `DeltaReduces.parallel`, Lemma 15):
  extending both `C` and `C'` by any disjoint circuit `C₀` preserves `δ`-reducibility under
  *arbitrarily correlated* joint local stochastic noise on `Loc ⊕ Loc₀`, via conditioning and
  slack-padding onto the empty fault path.
* **Condition for reducibility** (`DeltaReduction.ofWitness`, `DeltaReduction.ofPartition`,
  `DeltaReduction.ofThreshold`, Lemma 16): a failure family bounded by `δ` together with pairwise
  disjoint malignant witnesses for `mapPath Φ` on normal fault paths implies `δ`-reducibility,
  with explicit two-rate partitioned (`Loc₁ ⊕ Loc₂`) and weight-threshold (`#(Φ ∩ R) > t`)
  specializations.
* **Reducibility of rectangles** (`RectangleReduction`, `RectangleReduction.deltaReduces`,
  `RectangleReduction.deltaReduces_twoRate`, `RectangleReduction.deltaReduces_threshold`,
  `RectangleReduction.extend_deltaReduces`, Lemma 17): packages an incoming-plus-gadget
  rectangle reducing to a non-faulty logical operation with residual wait locations `LocOut`,
  lifting into any surrounding circuit context and chaining across a compiled circuit.
* **Exact `δ = 0` bridge and closed-circuit accuracy**: `LevelReduction.toDeltaReduces` embeds
  Gottesman-style `LevelReduction` as the `δ = 0` case, `DeltaReduces.toLevelReduces` recovers
  `LevelReduces` at `δ = 0`, and `DeltaReduces.statDist_out_ideal_le` /
  `DeltaReduces.chain_statDist_out_ideal_le` bound `statDist ν.out N₀.ideal ≤ δ + ∑ L, q L` for
  closed noisy circuits.

Source: S. Tamiya, M. Koashi, and H. Yamasaki, *Polylog-time- and constant-space-overhead
fault-tolerant quantum computation with quantum low-density parity-check codes*,
arXiv:2411.03683v2, Appendix A (Definitions 12–13, Lemmas 14–17).

## Main definitions

* `IncompleteCircuit Loc Sem`: realizations indexed by fault paths with semantics in `Sem`.
* `NoisyCircuit.toIncompleteCircuit`, `IncompleteCircuit.compose`.
* `DeltaReduction C C' p q δ`, `DeltaReduces C C' p q δ`: circuit `δ`-reducibility with flag.
* `RectangleReduction Rec Rec'`: rectangle reducibility data with incoming and gadget locations.

## Main statements

* `DeltaReduces.refl`, `DeltaReduces.mono`, `DeltaReduces.trans`, `DeltaReduces.chain`.
* `DeltaReduces.extend`, `DeltaReduces.extend_left`, `DeltaReduces.parallel`.
* `DeltaReduction.ofWitness`, `DeltaReduction.ofPartition`, `DeltaReduction.ofThreshold`.
* `RectangleReduction.deltaReduces`, `RectangleReduction.deltaReduces_twoRate`,
  `RectangleReduction.deltaReduces_threshold`, `RectangleReduction.extend_deltaReduces`.
* `LevelReduction.toDeltaReduces`, `DeltaReduces.toLevelReduces`,
  `DeltaReduces.statDist_out_ideal_le`, `DeltaReduces.chain_statDist_out_ideal_le`.
-/

open Finset

universe u v w

/-! ### Part 1: Incomplete circuits and sum-location projections -/

/-- An **incomplete circuit** with locations `Loc` and semantic space `Sem` (Tamiya–Koashi–Yamasaki,
arXiv:2411.03683v2, Definition 12): realizations are indexed by fault paths `Φ : Finset Loc`,
every realization carries a semantic value in `Sem`, and every fault-free realization equals the
ideal semantics. -/
structure IncompleteCircuit (Loc : Type u) (Sem : Type v) where
  /-- The realizations of the incomplete circuit whose faults are confined to `Φ`. -/
  Real : Finset Loc → Type w
  /-- The semantic action (e.g., quantum channel or outcome law) of a realization. -/
  sem : {Φ : Finset Loc} → Real Φ → Sem
  /-- The ideal (fault-free) semantic action. -/
  ideal : Sem
  /-- A fault-free realization has the ideal semantics. -/
  sem_empty : ∀ r : Real ∅, sem r = ideal

namespace IncompleteCircuit

variable {Loc : Type u} {Sem : Type v}

/-- A realization whose fault path equals `∅` has the ideal semantics. -/
theorem sem_eq_ideal (C : IncompleteCircuit Loc Sem) {Φ : Finset Loc} (r : C.Real Φ)
    (h : Φ = ∅) : C.sem r = C.ideal := by
  subst h
  exact C.sem_empty r

/-- Transporting a realization along an equality of fault paths preserves its semantics. -/
theorem sem_cast (C : IncompleteCircuit Loc Sem) {Φ Ψ : Finset Loc} (h : Φ = Ψ)
    (r : C.Real Φ) : C.sem (h ▸ r) = C.sem r := by
  cases h; rfl

end IncompleteCircuit

/-- View a closed `NoisyCircuit Loc Out` as an `IncompleteCircuit Loc (Out → ℝ)` whose semantics
is the classical outcome distribution. -/
def NoisyCircuit.toIncompleteCircuit {Loc : Type u} {Out : Type v} [Fintype Out]
    (N : NoisyCircuit Loc Out) : IncompleteCircuit Loc (Out → ℝ) where
  Real := N.Real
  sem := N.out
  ideal := N.ideal
  sem_empty := N.out_empty

section SumFinset

variable {α β : Type*}

/-- The left (`Sum.inl`) locations occurring in a finset `Φ : Finset (α ⊕ β)`. -/
def filterInl (Φ : Finset (α ⊕ β)) : Finset α :=
  Φ.filterMap (fun x => match x with | Sum.inl a => some a | Sum.inr _ => none)
    (by rintro _ _ b h1 h2; cases ‹α ⊕ β› <;> cases ‹α ⊕ β› <;> simp_all)

/-- The right (`Sum.inr`) locations occurring in a finset `Φ : Finset (α ⊕ β)`. -/
def filterInr (Φ : Finset (α ⊕ β)) : Finset β :=
  Φ.filterMap (fun x => match x with | Sum.inl _ => none | Sum.inr b => some b)
    (by rintro _ _ b h1 h2; cases ‹α ⊕ β› <;> cases ‹α ⊕ β› <;> simp_all)

/-- Embed a finset of `α` into `Finset (α ⊕ β)` via `Sum.inl`. -/
def mapInl (S : Finset α) : Finset (α ⊕ β) :=
  S.map ⟨Sum.inl, Sum.inl_injective⟩

/-- Embed a finset of `β` into `Finset (α ⊕ β)` via `Sum.inr`. -/
def mapInr (S : Finset β) : Finset (α ⊕ β) :=
  S.map ⟨Sum.inr, Sum.inr_injective⟩

@[simp]
theorem mem_filterInl {Φ : Finset (α ⊕ β)} {a : α} :
    a ∈ filterInl Φ ↔ Sum.inl a ∈ Φ := by
  simp only [filterInl, mem_filterMap]
  constructor
  · rintro ⟨x, hx, h⟩
    cases x <;> simp_all
  · intro h
    exact ⟨Sum.inl a, h, rfl⟩

@[simp]
theorem mem_filterInr {Φ : Finset (α ⊕ β)} {b : β} :
    b ∈ filterInr Φ ↔ Sum.inr b ∈ Φ := by
  simp only [filterInr, mem_filterMap]
  constructor
  · rintro ⟨x, hx, h⟩
    cases x <;> simp_all
  · intro h
    exact ⟨Sum.inr b, h, rfl⟩

@[simp]
theorem filterInl_empty : filterInl (∅ : Finset (α ⊕ β)) = ∅ := by
  ext a; simp

@[simp]
theorem filterInr_empty : filterInr (∅ : Finset (α ⊕ β)) = ∅ := by
  ext b; simp

@[simp]
theorem mem_mapInl {S : Finset α} {x : α ⊕ β} :
    x ∈ (mapInl S : Finset (α ⊕ β)) ↔ ∃ a ∈ S, Sum.inl a = x := by
  simp [mapInl]

@[simp]
theorem mem_mapInr {S : Finset β} {x : α ⊕ β} :
    x ∈ (mapInr S : Finset (α ⊕ β)) ↔ ∃ b ∈ S, Sum.inr b = x := by
  simp [mapInr]

theorem disjoint_mapInl_mapInr (S₁ : Finset α) (S₂ : Finset β) :
    Disjoint (mapInl S₁ : Finset (α ⊕ β)) (mapInr S₂) := by
  rw [disjoint_left]
  intro x h1 h2
  obtain ⟨a, _, rfl⟩ := mem_mapInl.mp h1
  obtain ⟨b, _, hb⟩ := mem_mapInr.mp h2
  exact Sum.inl_ne_inr hb.symm

theorem mapInl_union_mapInr_filter [DecidableEq α] [DecidableEq β] (Φ : Finset (α ⊕ β)) :
    mapInl (filterInl Φ) ∪ mapInr (filterInr Φ) = Φ := by
  ext x
  cases x with
  | inl a => simp
  | inr b => simp

@[simp]
theorem filterInl_mapInl_union_mapInr [DecidableEq α] [DecidableEq β]
    (S₁ : Finset α) (S₂ : Finset β) :
    filterInl (mapInl S₁ ∪ mapInr S₂) = S₁ := by
  ext a; simp

@[simp]
theorem filterInr_mapInl_union_mapInr [DecidableEq α] [DecidableEq β]
    (S₁ : Finset α) (S₂ : Finset β) :
    filterInr (mapInl S₁ ∪ mapInr S₂) = S₂ := by
  ext b; simp

theorem subset_iff_filterInl_and_filterInr {S Φ : Finset (α ⊕ β)} :
    S ⊆ Φ ↔ filterInl S ⊆ filterInl Φ ∧ filterInr S ⊆ filterInr Φ := by
  constructor
  · intro h
    exact ⟨fun a ha => mem_filterInl.mpr (h (mem_filterInl.mp ha)),
      fun b hb => mem_filterInr.mpr (h (mem_filterInr.mp hb))⟩
  · rintro ⟨h1, h2⟩ x hx
    cases x with
    | inl a => exact mem_filterInl.mp (h1 (mem_filterInl.mpr hx))
    | inr b => exact mem_filterInr.mp (h2 (mem_filterInr.mpr hx))

theorem prod_sum_elim (p₁ : α → ℝ) (p₂ : β → ℝ) (S : Finset (α ⊕ β)) :
    ∏ x ∈ S, Sum.elim p₁ p₂ x = (∏ a ∈ filterInl S, p₁ a) * (∏ b ∈ filterInr S, p₂ b) := by
  classical
  conv_lhs => rw [← mapInl_union_mapInr_filter S]
  rw [prod_union (disjoint_mapInl_mapInr _ _)]
  simp [mapInl, mapInr]

theorem prod_sum_elim_le_pow {p₁ : α → ℝ} {p₂ : β → ℝ} {r₁ r₂ : ℝ}
    (hp₁0 : ∀ a, 0 ≤ p₁ a) (hp₂0 : ∀ b, 0 ≤ p₂ b)
    (hp₁ : ∀ a, p₁ a ≤ r₁) (hp₂ : ∀ b, p₂ b ≤ r₂) (S : Finset (α ⊕ β)) :
    ∏ x ∈ S, Sum.elim p₁ p₂ x ≤ r₁ ^ (filterInl S).card * r₂ ^ (filterInr S).card := by
  rw [prod_sum_elim]
  have h1 : ∏ a ∈ filterInl S, p₁ a ≤ r₁ ^ (filterInl S).card :=
    calc ∏ a ∈ filterInl S, p₁ a ≤ ∏ _a ∈ filterInl S, r₁ :=
          prod_le_prod₀ (fun a _ => hp₁0 a) (fun a _ => hp₁ a)
      _ = r₁ ^ (filterInl S).card := prod_const r₁
  have h2 : ∏ b ∈ filterInr S, p₂ b ≤ r₂ ^ (filterInr S).card :=
    calc ∏ b ∈ filterInr S, p₂ b ≤ ∏ _b ∈ filterInr S, r₂ :=
          prod_le_prod₀ (fun b _ => hp₂0 b) (fun b _ => hp₂ b)
      _ = r₂ ^ (filterInr S).card := prod_const r₂
  exact mul_le_mul h1 h2 (prod_nonneg fun b _ => hp₂0 b)
    ((prod_nonneg fun a _ => hp₁0 a).trans h1)

end SumFinset

/-- Combine two disjoint incomplete circuits `C` (on `Loc`) and `C₀` (on `Loc₀`) into an
incomplete circuit on `Loc ⊕ Loc₀` via any semantic combiner `combine : Sem → Sem₀ → SemOut`
(covering sequential composition, parallel tensor products, and arbitrary contextual
embeddings). -/
def IncompleteCircuit.compose {Loc Loc₀ Sem Sem₀ SemOut : Type*}
    [DecidableEq Loc] [DecidableEq Loc₀] (combine : Sem → Sem₀ → SemOut)
    (C : IncompleteCircuit Loc Sem) (C₀ : IncompleteCircuit Loc₀ Sem₀) :
    IncompleteCircuit (Loc ⊕ Loc₀) SemOut where
  Real Φ := C.Real (filterInl Φ) × C₀.Real (filterInr Φ)
  sem r := combine (C.sem r.1) (C₀.sem r.2)
  ideal := combine C.ideal C₀.ideal
  sem_empty r := by
    rw [C.sem_eq_ideal r.1 filterInl_empty, C₀.sem_eq_ideal r.2 filterInr_empty]

/-! ### Part 2: Circuit `δ`-reducibility (TKY Definition 13) -/

/-- Witness data for **circuit `δ`-reducibility** from `(C, p)` to `(C', q)`
(Tamiya–Koashi–Yamasaki, arXiv:2411.03683v2, Definition 13):
a binary failure flag `flag : Finset Loc → Bool` (`m ∈ {0, 1}`), a reduced fault-path map
`mapPath : Finset Loc → Finset Loc'`, exact semantic simulation on every non-failing fault path
(`flag Φ = false`), failure probability at most `δ`, and local stochasticity with rates `q` on
the non-failing (`flag Φ = false`) branch for every local stochastic distribution `w` with
rates `p`. -/
structure DeltaReduction {Loc Loc' Sem : Type*} [Fintype Loc] [DecidableEq Loc]
    [Fintype Loc'] [DecidableEq Loc']
    (C : IncompleteCircuit Loc Sem) (C' : IncompleteCircuit Loc' Sem)
    (p : Loc → ℝ) (q : Loc' → ℝ) (δ : ℝ) where
  /-- The binary failure flag (`false` = normal `m = 0`, `true` = failure `m = 1`). -/
  flag : Finset Loc → Bool
  /-- The reduced fault path in `C'` when the failure flag is `false`. -/
  mapPath : Finset Loc → Finset Loc'
  /-- Semantic simulation on every normal fault path (`flag Φ = false`). -/
  sim : ∀ {Φ : Finset Loc}, flag Φ = false → ∀ r : C.Real Φ,
    ∃ r' : C'.Real (mapPath Φ), C'.sem r' = C.sem r
  /-- Under any local stochastic noise with rates `p`, the failure probability is at most `δ`. -/
  flag_le : ∀ {w : Finset Loc → ℝ}, IsLocalStochastic w p →
    ∑ Φ with flag Φ = true, w Φ ≤ δ
  /-- Under any local stochastic noise with rates `p`, the joint normal-and-faulty probability
  for every target subset `S'` is at most `∏ l' ∈ S', q l'`. -/
  superset_le : ∀ {w : Finset Loc → ℝ}, IsLocalStochastic w p →
    ∀ S' : Finset Loc',
      ∑ Φ with flag Φ = false ∧ S' ⊆ mapPath Φ, w Φ ≤ ∏ l' ∈ S', q l'

/-- **Circuit `δ`-reducibility** (`(C, p)` is `δ`-reducible to `(C', q)`,
Tamiya–Koashi–Yamasaki, arXiv:2411.03683v2, Definition 13): existence of a `DeltaReduction`
from `(C, p)` to `(C', q)` with failure probability bound `δ`. -/
def DeltaReduces {Loc Loc' Sem : Type*} [Fintype Loc] [DecidableEq Loc]
    [Fintype Loc'] [DecidableEq Loc']
    (C : IncompleteCircuit Loc Sem) (C' : IncompleteCircuit Loc' Sem)
    (p : Loc → ℝ) (q : Loc' → ℝ) (δ : ℝ) : Prop :=
  Nonempty (DeltaReduction C C' p q δ)

/-- The point distribution concentrated on the empty fault path `∅` is local stochastic for
every nonnegative rate assignment `p`. -/
theorem isLocalStochastic_pointDistOn_empty {Loc : Type*} [Fintype Loc] [DecidableEq Loc]
    {p : Loc → ℝ} (hp : ∀ l, 0 ≤ p l) :
    IsLocalStochastic (pointDistOn (∅ : Finset Loc)) p where
  nonneg := (isProbDist_pointDistOn ∅).nonneg
  sum_eq_one := (isProbDist_pointDistOn ∅).sum_eq_one
  sum_superset_le S := by
    by_cases hS : S = ∅
    · subst hS
      simp [(isProbDist_pointDistOn (∅ : Finset Loc)).sum_eq_one]
    · have hzero : ∑ Φ with S ⊆ Φ, pointDistOn (∅ : Finset Loc) Φ = 0 := by
        refine sum_eq_zero fun Φ hΦ => ?_
        have hne : Φ ≠ ∅ := fun h => hS (subset_empty.mp (h ▸ (mem_filter.mp hΦ).2))
        exact pointDistOn_of_ne hne
      rw [hzero]
      exact prod_nonneg fun l _ => hp l

namespace DeltaReduction

section Basic

variable {Loc Loc' Sem : Type*} [Fintype Loc] [DecidableEq Loc]
  [Fintype Loc'] [DecidableEq Loc']
  {C : IncompleteCircuit Loc Sem} {C' : IncompleteCircuit Loc' Sem}
  {p : Loc → ℝ} {q : Loc' → ℝ} {δ : ℝ}

/-- If all source rates `p` are nonnegative, `δ` in any `DeltaReduction` is nonnegative. -/
theorem delta_nonneg (R : DeltaReduction C C' p q δ) (hp : ∀ l, 0 ≤ p l) : 0 ≤ δ := by
  have h := R.flag_le (isLocalStochastic_pointDistOn_empty hp)
  exact (sum_nonneg fun Φ _ => (isProbDist_pointDistOn (∅ : Finset Loc)).nonneg Φ).trans h

/-- If all source rates `p` are nonnegative, every target rate `q l'` is nonnegative. -/
theorem target_rate_nonneg (R : DeltaReduction C C' p q δ) (hp : ∀ l, 0 ≤ p l) (l' : Loc') :
    0 ≤ q l' := by
  have h := R.superset_le (isLocalStochastic_pointDistOn_empty hp) {l'}
  rw [prod_singleton] at h
  exact (sum_nonneg fun Φ _ => (isProbDist_pointDistOn (∅ : Finset Loc)).nonneg Φ).trans h

/-- Reflexivity: every incomplete circuit is `0`-reducible to itself with identical rates. -/
def refl (C : IncompleteCircuit Loc Sem) (p : Loc → ℝ) :
    DeltaReduction C C p p 0 where
  flag _ := false
  mapPath Φ := Φ
  sim _ r := ⟨r, rfl⟩
  flag_le _ := by simp
  superset_le hw S := by simpa using hw.sum_superset_le S

/-- Monotonicity: lowering source rates, raising target rates, or relaxing `δ` preserves
`δ`-reducibility. -/
def mono (R : DeltaReduction C C' p q δ) {p₁ : Loc → ℝ} {q₁ : Loc' → ℝ} {δ₁ : ℝ}
    (hp : ∀ l, p₁ l ≤ p l) (hq : ∀ l', q l' ≤ q₁ l') (hδ : δ ≤ δ₁) :
    DeltaReduction C C' p₁ q₁ δ₁ where
  flag := R.flag
  mapPath := R.mapPath
  sim := R.sim
  flag_le hw := (R.flag_le (hw.mono hp)).trans hδ
  superset_le hw S' := by
    have hq0 : ∀ l', 0 ≤ q l' := R.target_rate_nonneg fun l => (hw.rate_nonneg l).trans (hp l)
    exact (R.superset_le (hw.mono hp) S').trans
      (prod_le_prod₀ (fun l' _ => hq0 l') (fun l' _ => hq l'))

end Basic

/-! ### Part 3: Transitive rule (TKY Lemma 14) -/

section Transitive

variable {Loc₁ Loc₂ Loc₃ Sem : Type*}
  [Fintype Loc₁] [DecidableEq Loc₁]
  [Fintype Loc₂] [DecidableEq Loc₂]
  [Fintype Loc₃] [DecidableEq Loc₃]

/-- Pushforward of a fault-path weight `w` across `R₁ : DeltaReduction C₁ C₂ p q δ₁`, routing all
failing mass (`flag Φ = true`) onto the empty fault path `∅ : Finset Loc₂`. -/
def pushWeight {C₁ : IncompleteCircuit Loc₁ Sem} {C₂ : IncompleteCircuit Loc₂ Sem}
    {p : Loc₁ → ℝ} {q : Loc₂ → ℝ} {δ₁ : ℝ}
    (R₁ : DeltaReduction C₁ C₂ p q δ₁) (w : Finset Loc₁ → ℝ) (Ψ : Finset Loc₂) : ℝ :=
  (∑ Φ with R₁.flag Φ = false ∧ R₁.mapPath Φ = Ψ, w Φ) +
    if Ψ = ∅ then ∑ Φ with R₁.flag Φ = true, w Φ else 0

theorem pushWeight_nonneg {C₁ : IncompleteCircuit Loc₁ Sem} {C₂ : IncompleteCircuit Loc₂ Sem}
    {p : Loc₁ → ℝ} {q : Loc₂ → ℝ} {δ₁ : ℝ}
    (R₁ : DeltaReduction C₁ C₂ p q δ₁) {w : Finset Loc₁ → ℝ} (hw : ∀ Φ, 0 ≤ w Φ)
    (Ψ : Finset Loc₂) : 0 ≤ R₁.pushWeight w Ψ := by
  unfold pushWeight
  refine add_nonneg (sum_nonneg fun Φ _ => hw Φ) ?_
  split_ifs
  · exact sum_nonneg fun Φ _ => hw Φ
  · exact le_rfl

theorem sum_pushWeight_eq_sum {C₁ : IncompleteCircuit Loc₁ Sem} {C₂ : IncompleteCircuit Loc₂ Sem}
    {p : Loc₁ → ℝ} {q : Loc₂ → ℝ} {δ₁ : ℝ}
    (R₁ : DeltaReduction C₁ C₂ p q δ₁) (w : Finset Loc₁ → ℝ) :
    ∑ Ψ, R₁.pushWeight w Ψ = ∑ Φ, w Φ := by
  unfold pushWeight
  rw [sum_add_distrib]
  have h1 : ∑ Ψ : Finset Loc₂, ∑ Φ with R₁.flag Φ = false ∧ R₁.mapPath Φ = Ψ, w Φ =
      ∑ Φ with R₁.flag Φ = false, w Φ := by
    rw [← sum_fiberwise_of_maps_to (g := R₁.mapPath)
      (s := univ.filter fun Φ => R₁.flag Φ = false) (t := univ) (fun _ _ => mem_univ _) w]
    refine sum_congr rfl fun Ψ _ => ?_
    congr 1; ext Φ; simp
  have h2 : ∑ Ψ : Finset Loc₂, (if Ψ = ∅ then ∑ Φ with R₁.flag Φ = true, w Φ else 0) =
      ∑ Φ with R₁.flag Φ = true, w Φ := by
    simp
  rw [h1, h2]
  have hpart : (univ.filter fun Φ => R₁.flag Φ = false) ∪
      (univ.filter fun Φ => R₁.flag Φ = true) = univ := by
    ext Φ; cases h : R₁.flag Φ <;> simp [h]
  have hdisj : Disjoint (univ.filter fun Φ => R₁.flag Φ = false)
      (univ.filter fun Φ => R₁.flag Φ = true) := by
    rw [disjoint_left]; intro Φ h1 h2
    simp only [mem_filter] at h1 h2
    exact Bool.false_ne_true (h1.2.symm.trans h2.2)
  rw [← sum_union hdisj, hpart]

theorem isLocalStochastic_pushWeight {C₁ : IncompleteCircuit Loc₁ Sem}
    {C₂ : IncompleteCircuit Loc₂ Sem} {p : Loc₁ → ℝ} {q : Loc₂ → ℝ} {δ₁ : ℝ}
    (R₁ : DeltaReduction C₁ C₂ p q δ₁) {w : Finset Loc₁ → ℝ} (hw : IsLocalStochastic w p) :
    IsLocalStochastic (R₁.pushWeight w) q where
  nonneg := R₁.pushWeight_nonneg hw.nonneg
  sum_eq_one := (R₁.sum_pushWeight_eq_sum w).trans hw.sum_eq_one
  sum_superset_le S := by
    by_cases hS : S = ∅
    · subst hS
      simpa using (R₁.sum_pushWeight_eq_sum w).trans hw.sum_eq_one |>.le
    · have hEq : ∑ Ψ with S ⊆ Ψ, R₁.pushWeight w Ψ =
          ∑ Φ with R₁.flag Φ = false ∧ S ⊆ R₁.mapPath Φ, w Φ := by
        have hdrop : ∀ Ψ ∈ univ.filter (fun Ψ : Finset Loc₂ => S ⊆ Ψ),
            R₁.pushWeight w Ψ = ∑ Φ with R₁.flag Φ = false ∧ R₁.mapPath Φ = Ψ, w Φ := by
          intro Ψ hΨ
          have hne : Ψ ≠ ∅ := fun h => hS (subset_empty.mp (h ▸ (mem_filter.mp hΨ).2))
          simp [pushWeight, hne]
        rw [sum_congr rfl hdrop]
        rw [← sum_fiberwise_of_maps_to (g := R₁.mapPath)
          (s := univ.filter fun Φ => R₁.flag Φ = false ∧ S ⊆ R₁.mapPath Φ)
          (t := univ.filter fun Ψ : Finset Loc₂ => S ⊆ Ψ)
          (fun Φ hΦ => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hΦ).2.2⟩) w]
        refine sum_congr rfl fun Ψ hΨ => ?_
        congr 1; ext Φ
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨h1, rfl⟩; exact ⟨⟨h1, (mem_filter.mp hΨ).2⟩, rfl⟩
        · rintro ⟨⟨h1, _⟩, rfl⟩; exact ⟨h1, rfl⟩
      rw [hEq]
      exact R₁.superset_le hw S

/-- **Transitive rule** (Tamiya–Koashi–Yamasaki, arXiv:2411.03683v2, Lemma 14):
if `(C₁, p)` is `δ₁`-reducible to `(C₂, q)` and `(C₂, q)` is `δ₂`-reducible to `(C₃, r)`, then
`(C₁, p)` is `(δ₁ + δ₂)`-reducible to `(C₃, r)`. -/
def trans {C₁ : IncompleteCircuit Loc₁ Sem} {C₂ : IncompleteCircuit Loc₂ Sem}
    {C₃ : IncompleteCircuit Loc₃ Sem} {p : Loc₁ → ℝ} {q : Loc₂ → ℝ} {r : Loc₃ → ℝ}
    {δ₁ δ₂ : ℝ} (R₁ : DeltaReduction C₁ C₂ p q δ₁) (R₂ : DeltaReduction C₂ C₃ q r δ₂) :
    DeltaReduction C₁ C₃ p r (δ₁ + δ₂) where
  flag Φ := R₁.flag Φ || R₂.flag (R₁.mapPath Φ)
  mapPath Φ := R₂.mapPath (R₁.mapPath Φ)
  sim {Φ} hflag r₁ := by
    have h1 : R₁.flag Φ = false := by
      cases hf : R₁.flag Φ <;> simp [hf] at hflag ⊢
    have h2 : R₂.flag (R₁.mapPath Φ) = false := by
      simpa [h1] using hflag
    obtain ⟨r₂, hr₂⟩ := R₁.sim h1 r₁
    obtain ⟨r₃, hr₃⟩ := R₂.sim h2 r₂
    exact ⟨r₃, hr₃.trans hr₂⟩
  flag_le {w} hw := by
    have hp0 : ∀ l, 0 ≤ p l := hw.rate_nonneg
    have hq0 : ∀ l, 0 ≤ q l := R₁.target_rate_nonneg hp0
    have hδ₁0 : 0 ≤ δ₁ := R₁.delta_nonneg hp0
    cases h0 : R₂.flag ∅
    · have hpart : ∑ Φ with (R₁.flag Φ || R₂.flag (R₁.mapPath Φ)) = true, w Φ =
          (∑ Φ with R₁.flag Φ = true, w Φ) +
            ∑ Φ with R₁.flag Φ = false ∧ R₂.flag (R₁.mapPath Φ) = true, w Φ := by
        have hdisj : Disjoint (univ.filter fun Φ => R₁.flag Φ = true)
            (univ.filter fun Φ => R₁.flag Φ = false ∧ R₂.flag (R₁.mapPath Φ) = true) := by
          rw [disjoint_left]; intro Φ h1 h2
          simp only [mem_filter] at h1 h2
          exact Bool.false_ne_true (h2.2.1.symm.trans h1.2)
        rw [← sum_union hdisj]
        congr 1; ext Φ
        cases h1 : R₁.flag Φ <;> cases h2 : R₂.flag (R₁.mapPath Φ) <;> simp [h1, h2]
      have hsecond : ∑ Φ with R₁.flag Φ = false ∧ R₂.flag (R₁.mapPath Φ) = true, w Φ =
          ∑ Ψ with R₂.flag Ψ = true, R₁.pushWeight w Ψ := by
        have hdrop : ∀ Ψ ∈ univ.filter (fun Ψ : Finset Loc₂ => R₂.flag Ψ = true),
            R₁.pushWeight w Ψ = ∑ Φ with R₁.flag Φ = false ∧ R₁.mapPath Φ = Ψ, w Φ := by
          intro Ψ hΨ
          have hne : Ψ ≠ ∅ := fun h => by
            have := (mem_filter.mp hΨ).2
            rw [h, h0] at this; exact Bool.false_ne_true this
          simp [pushWeight, hne]
        rw [sum_congr rfl hdrop]
        rw [← sum_fiberwise_of_maps_to (g := R₁.mapPath)
          (s := univ.filter fun Φ => R₁.flag Φ = false ∧ R₂.flag (R₁.mapPath Φ) = true)
          (t := univ.filter fun Ψ : Finset Loc₂ => R₂.flag Ψ = true)
          (fun Φ hΦ => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hΦ).2.2⟩) w]
        refine sum_congr rfl fun Ψ hΨ => ?_
        congr 1; ext Φ
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨⟨h1, _⟩, rfl⟩; exact ⟨h1, rfl⟩
        · rintro ⟨h1, rfl⟩; exact ⟨⟨h1, (mem_filter.mp hΨ).2⟩, rfl⟩
      rw [hpart, hsecond]
      exact add_le_add (R₁.flag_le hw) (R₂.flag_le (R₁.isLocalStochastic_pushWeight hw))
    · have h1le : (1 : ℝ) ≤ δ₂ := by
        have h := R₂.flag_le (isLocalStochastic_pointDistOn_empty hq0)
        have hsum : ∑ Ψ with R₂.flag Ψ = true, pointDistOn (∅ : Finset Loc₂) Ψ = 1 := by
          rw [sum_eq_single (∅ : Finset Loc₂)]
          · exact pointDistOn_self ∅
          · intro Ψ _ hne; exact pointDistOn_of_ne hne
          · intro hnot; exact absurd (mem_filter.mpr ⟨mem_univ (∅ : Finset Loc₂), h0⟩) hnot
        linarith
      have hle1 : ∑ Φ with (R₁.flag Φ || R₂.flag (R₁.mapPath Φ)) = true, w Φ ≤ 1 := by
        rw [← hw.sum_eq_one]
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun Φ _ _ => hw.nonneg Φ
      linarith
  superset_le {w} hw S₃ := by
    have hle : ∑ Φ with (R₁.flag Φ || R₂.flag (R₁.mapPath Φ)) = false ∧
          S₃ ⊆ R₂.mapPath (R₁.mapPath Φ), w Φ ≤
        ∑ Ψ with R₂.flag Ψ = false ∧ S₃ ⊆ R₂.mapPath Ψ, R₁.pushWeight w Ψ := by
      have hEq : ∑ Φ with (R₁.flag Φ || R₂.flag (R₁.mapPath Φ)) = false ∧
            S₃ ⊆ R₂.mapPath (R₁.mapPath Φ), w Φ =
          ∑ Ψ with R₂.flag Ψ = false ∧ S₃ ⊆ R₂.mapPath Ψ,
            ∑ Φ with R₁.flag Φ = false ∧ R₁.mapPath Φ = Ψ, w Φ := by
        rw [← sum_fiberwise_of_maps_to (g := R₁.mapPath)
          (s := univ.filter fun Φ =>
            (R₁.flag Φ || R₂.flag (R₁.mapPath Φ)) = false ∧ S₃ ⊆ R₂.mapPath (R₁.mapPath Φ))
          (t := univ.filter fun Ψ : Finset Loc₂ => R₂.flag Ψ = false ∧ S₃ ⊆ R₂.mapPath Ψ)
          (fun Φ hΦ => by
            obtain ⟨hf, hs⟩ := (mem_filter.mp hΦ).2
            have h2 : R₂.flag (R₁.mapPath Φ) = false := by
              cases h1 : R₁.flag Φ <;> simp_all
            exact mem_filter.mpr ⟨mem_univ _, h2, hs⟩) w]
        refine sum_congr rfl fun Ψ hΨ => ?_
        congr 1; ext Φ
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨⟨hf, _⟩, rfl⟩
          have h1 : R₁.flag Φ = false := by cases h : R₁.flag Φ <;> simp [h] at hf ⊢
          exact ⟨h1, rfl⟩
        · rintro ⟨h1, rfl⟩
          obtain ⟨h2, hs⟩ := (mem_filter.mp hΨ).2
          exact ⟨⟨by simp [h1, h2], hs⟩, rfl⟩
      rw [hEq]
      refine sum_le_sum fun Ψ _ => ?_
      unfold pushWeight
      have htail : 0 ≤ (if Ψ = ∅ then ∑ Φ with R₁.flag Φ = true, w Φ else 0) := by
        split_ifs
        · exact sum_nonneg fun Φ _ => hw.nonneg Φ
        · exact le_rfl
      linarith
    exact hle.trans (R₂.superset_le (R₁.isLocalStochastic_pushWeight hw) S₃)

end Transitive

/-! ### Part 4: Extension rule (TKY Lemma 15) -/

section Extension

variable {Loc Loc' Loc₀ Sem Sem₀ SemOut : Type*}
  [Fintype Loc] [DecidableEq Loc]
  [Fintype Loc'] [DecidableEq Loc']
  [Fintype Loc₀] [DecidableEq Loc₀]

/-- Conditional-and-padded marginal weight on `Finset Loc` obtained from a joint weight `w` on
`Finset (Loc ⊕ Loc₀)` by conditioning on `S₀ ⊆ filterInr Φ`, rescaling by `1 / Q₀` where
`Q₀ = ∏ b ∈ S₀, p₀ b`, and placing the nonnegative slack `1 - P₀ / Q₀` onto `∅`. -/
noncomputable def condPadWeight (w : Finset (Loc ⊕ Loc₀) → ℝ) (p₀ : Loc₀ → ℝ)
    (S₀ : Finset Loc₀) (Φ₁ : Finset Loc) : ℝ :=
  let Q₀ := ∏ b ∈ S₀, p₀ b
  let P₀ := ∑ Φ with S₀ ⊆ filterInr Φ, w Φ
  (if Φ₁ = ∅ then 1 - P₀ / Q₀ else 0) +
    (1 / Q₀) * ∑ Φ with filterInl Φ = Φ₁ ∧ S₀ ⊆ filterInr Φ, w Φ

private theorem isLocalStochastic_condPadWeight {w : Finset (Loc ⊕ Loc₀) → ℝ}
    {p : Loc → ℝ} {p₀ : Loc₀ → ℝ} (hw : IsLocalStochastic w (Sum.elim p p₀))
    {S₀ : Finset Loc₀} (hQ₀ : 0 < ∏ b ∈ S₀, p₀ b) :
    IsLocalStochastic (condPadWeight w p₀ S₀) p := by
  let Q₀ := ∏ b ∈ S₀, p₀ b
  let P₀ := ∑ Φ with S₀ ⊆ filterInr Φ, w Φ
  have hP₀_le : P₀ ≤ Q₀ := by
    have hEq : P₀ = ∑ Φ with (mapInr S₀ : Finset (Loc ⊕ Loc₀)) ⊆ Φ, w Φ := by
      dsimp only [P₀]
      congr 1; ext Φ
      simp only [mem_filter, mem_univ, true_and, subset_iff_filterInl_and_filterInr]
      have h1 : filterInl (mapInr S₀ : Finset (Loc ⊕ Loc₀)) = ∅ := by ext a; simp
      have h2 : filterInr (mapInr S₀ : Finset (Loc ⊕ Loc₀)) = S₀ := by ext b; simp
      simp [h1, h2]
    rw [hEq]
    have hbound := hw.sum_superset_le (mapInr S₀ : Finset (Loc ⊕ Loc₀))
    have hprod : ∏ x ∈ (mapInr S₀ : Finset (Loc ⊕ Loc₀)), Sum.elim p p₀ x = Q₀ := by
      simp [mapInr, Q₀]
    rwa [hprod] at hbound
  have hslack : 0 ≤ 1 - P₀ / Q₀ := by
    rw [sub_nonneg, div_le_one hQ₀]; exact hP₀_le
  have hfib : ∑ Φ₁ : Finset Loc, ∑ Φ with filterInl Φ = Φ₁ ∧ S₀ ⊆ filterInr Φ, w Φ = P₀ := by
    dsimp only [P₀]
    rw [← sum_fiberwise_of_maps_to (g := filterInl)
      (s := univ.filter fun Φ : Finset (Loc ⊕ Loc₀) => S₀ ⊆ filterInr Φ)
      (t := univ) (fun _ _ => mem_univ _) w]
    refine sum_congr rfl fun Φ₁ _ => ?_
    congr 1; ext Φ; simp [and_comm]
  refine ⟨?_, ?_, ?_⟩
  · intro Φ₁
    unfold condPadWeight
    dsimp only
    refine add_nonneg ?_ (mul_nonneg (by positivity) (sum_nonneg fun Φ _ => hw.nonneg Φ))
    split_ifs
    · exact hslack
    · exact le_rfl
  · unfold condPadWeight
    dsimp only
    rw [sum_add_distrib, ← mul_sum, hfib]
    simp only [sum_ite_eq', mem_univ, ↓reduceIte]
    have hQne : Q₀ ≠ 0 := ne_of_gt hQ₀
    field_simp
    ring
  · intro T
    by_cases hT : T = ∅
    · subst hT
      have hsum : ∑ Φ₁ : Finset Loc, condPadWeight w p₀ S₀ Φ₁ = 1 := by
        unfold condPadWeight
        dsimp only
        rw [sum_add_distrib, ← mul_sum, hfib]
        simp only [sum_ite_eq', mem_univ, ↓reduceIte]
        have hQne : Q₀ ≠ 0 := ne_of_gt hQ₀
        field_simp; ring
      simpa using hsum.le
    · have hEq : ∑ Φ₁ with T ⊆ Φ₁, condPadWeight w p₀ S₀ Φ₁ =
          (1 / Q₀) * ∑ Φ with (mapInl T ∪ mapInr S₀ : Finset (Loc ⊕ Loc₀)) ⊆ Φ, w Φ := by
        have hdrop : ∀ Φ₁ ∈ univ.filter (fun Φ₁ : Finset Loc => T ⊆ Φ₁),
            condPadWeight w p₀ S₀ Φ₁ =
              (1 / Q₀) * ∑ Φ with filterInl Φ = Φ₁ ∧ S₀ ⊆ filterInr Φ, w Φ := by
          intro Φ₁ hΦ₁
          have hne : Φ₁ ≠ ∅ := fun h => hT (subset_empty.mp (h ▸ (mem_filter.mp hΦ₁).2))
          simp [condPadWeight, hne, Q₀]
        rw [sum_congr rfl hdrop, ← mul_sum]
        congr 1
        rw [← sum_fiberwise_of_maps_to (g := filterInl)
          (s := univ.filter fun Φ : Finset (Loc ⊕ Loc₀) =>
            (mapInl T ∪ mapInr S₀ : Finset (Loc ⊕ Loc₀)) ⊆ Φ)
          (t := univ.filter fun Φ₁ : Finset Loc => T ⊆ Φ₁)
          (fun Φ hΦ => by
            have h := (mem_filter.mp hΦ).2
            rw [subset_iff_filterInl_and_filterInr, filterInl_mapInl_union_mapInr] at h
            exact mem_filter.mpr ⟨mem_univ _, h.1⟩) w]
        refine sum_congr rfl fun Φ₁ hΦ₁ => ?_
        congr 1; ext Φ
        simp only [mem_filter, mem_univ, true_and, subset_iff_filterInl_and_filterInr,
          filterInl_mapInl_union_mapInr, filterInr_mapInl_union_mapInr]
        constructor
        · rintro ⟨rfl, h2⟩; exact ⟨⟨(mem_filter.mp hΦ₁).2, h2⟩, rfl⟩
        · rintro ⟨⟨_, h2⟩, rfl⟩; exact ⟨rfl, h2⟩
      rw [hEq]
      have hbound := hw.sum_superset_le (mapInl T ∪ mapInr S₀ : Finset (Loc ⊕ Loc₀))
      have hprod : ∏ x ∈ (mapInl T ∪ mapInr S₀ : Finset (Loc ⊕ Loc₀)), Sum.elim p p₀ x =
          (∏ a ∈ T, p a) * Q₀ := by
        rw [prod_sum_elim, filterInl_mapInl_union_mapInr, filterInr_mapInl_union_mapInr]
      rw [hprod] at hbound
      calc (1 / Q₀) * ∑ Φ with (mapInl T ∪ mapInr S₀ : Finset (Loc ⊕ Loc₀)) ⊆ Φ, w Φ
          ≤ (1 / Q₀) * ((∏ a ∈ T, p a) * Q₀) :=
            mul_le_mul_of_nonneg_left hbound (by positivity)
        _ = ∏ a ∈ T, p a := by
            have hQne : Q₀ ≠ 0 := ne_of_gt hQ₀
            field_simp

/-- **General contextual extension rule** (Tamiya–Koashi–Yamasaki, arXiv:2411.03683v2, Lemma 15):
given `R : DeltaReduction C C' p q δ` and any extended incomplete circuits `E` on `Loc ⊕ Loc₀`
and `E'` on `Loc' ⊕ Loc₀` whose realizations can be locally replaced on `Loc` whenever
`R.flag (filterInl Φ) = false`, the extended circuit `(E, Sum.elim p p₀)` is `δ`-reducible to
`(E', Sum.elim q p₀)` under *arbitrarily correlated* joint local stochastic noise. -/
def extend_of_sim {C : IncompleteCircuit Loc Sem} {C' : IncompleteCircuit Loc' Sem}
    {p : Loc → ℝ} {q : Loc' → ℝ} {δ : ℝ} (R : DeltaReduction C C' p q δ)
    (p₀ : Loc₀ → ℝ)
    (E : IncompleteCircuit (Loc ⊕ Loc₀) SemOut)
    (E' : IncompleteCircuit (Loc' ⊕ Loc₀) SemOut)
    (hsim : ∀ {Φ : Finset (Loc ⊕ Loc₀)}, R.flag (filterInl Φ) = false → ∀ r : E.Real Φ,
      ∃ r' : E'.Real (mapInl (R.mapPath (filterInl Φ)) ∪ mapInr (filterInr Φ)),
        E'.sem r' = E.sem r) :
    DeltaReduction E E' (Sum.elim p p₀) (Sum.elim q p₀) δ where
  flag Φ := R.flag (filterInl Φ)
  mapPath Φ := mapInl (R.mapPath (filterInl Φ)) ∪ mapInr (filterInr Φ)
  sim hflag r := hsim hflag r
  flag_le {w} hw := by
    have hw1 : IsLocalStochastic (condPadWeight w p₀ ∅) p :=
      isLocalStochastic_condPadWeight hw (by simp)
    have hEq : ∑ Φ with R.flag (filterInl Φ) = true, w Φ =
        ∑ Φ₁ with R.flag Φ₁ = true, condPadWeight w p₀ ∅ Φ₁ := by
      have hsimp : ∀ Φ₁ : Finset Loc,
          condPadWeight w p₀ ∅ Φ₁ = ∑ Φ with filterInl Φ = Φ₁, w Φ := by
        intro Φ₁
        simp [condPadWeight, hw.sum_eq_one]
      simp_rw [hsimp]
      rw [← sum_fiberwise_of_maps_to (g := filterInl)
        (s := univ.filter fun Φ : Finset (Loc ⊕ Loc₀) => R.flag (filterInl Φ) = true)
        (t := univ.filter fun Φ₁ : Finset Loc => R.flag Φ₁ = true)
        (fun Φ hΦ => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hΦ).2⟩) w]
      refine sum_congr rfl fun Φ₁ hΦ₁ => ?_
      congr 1; ext Φ
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨_, rfl⟩; rfl
      · rintro rfl; exact ⟨(mem_filter.mp hΦ₁).2, rfl⟩
    rw [hEq]
    exact R.flag_le hw1
  superset_le {w} hw S := by
    let S' := filterInl S
    let S₀ := filterInr S
    let Q₀ := ∏ b ∈ S₀, p₀ b
    have hp0 : ∀ a, 0 ≤ p a := fun a => hw.rate_nonneg (Sum.inl a)
    have hp₀0 : ∀ b, 0 ≤ p₀ b := fun b => hw.rate_nonneg (Sum.inr b)
    have hq0 : ∀ a', 0 ≤ q a' := R.target_rate_nonneg hp0
    have hQ₀_nonneg : 0 ≤ Q₀ := prod_nonneg fun b _ => hp₀0 b
    rw [prod_sum_elim]
    change ∑ Φ with R.flag (filterInl Φ) = false ∧
        S ⊆ mapInl (R.mapPath (filterInl Φ)) ∪ mapInr (filterInr Φ), w Φ ≤
      (∏ a' ∈ S', q a') * Q₀
    rcases eq_or_lt_of_le hQ₀_nonneg with hQ0 | hQpos
    · have hzero : ∑ Φ with S₀ ⊆ filterInr Φ, w Φ = 0 := by
        have hle : ∑ Φ with S₀ ⊆ filterInr Φ, w Φ ≤ Q₀ := by
          have hEq : (univ.filter fun Φ : Finset (Loc ⊕ Loc₀) => S₀ ⊆ filterInr Φ) =
              univ.filter fun Φ => (mapInr S₀ : Finset (Loc ⊕ Loc₀)) ⊆ Φ := by
            ext Φ
            simp only [mem_filter, mem_univ, true_and, subset_iff_filterInl_and_filterInr]
            have h1 : filterInl (mapInr S₀ : Finset (Loc ⊕ Loc₀)) = ∅ := by ext a; simp
            have h2 : filterInr (mapInr S₀ : Finset (Loc ⊕ Loc₀)) = S₀ := by ext b; simp
            simp [h1, h2]
          rw [hEq]
          have hbound := hw.sum_superset_le (mapInr S₀ : Finset (Loc ⊕ Loc₀))
          simpa [mapInr, Q₀] using hbound
        exact le_antisymm (hQ0 ▸ hle) (sum_nonneg fun Φ _ => hw.nonneg Φ)
      have hlhs0 : ∑ Φ with R.flag (filterInl Φ) = false ∧
          S ⊆ mapInl (R.mapPath (filterInl Φ)) ∪ mapInr (filterInr Φ), w Φ ≤ 0 := by
        rw [← hzero]
        refine sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) (fun Φ _ _ => hw.nonneg Φ)
        have hs := (mem_filter.mp hΦ).2.2
        rw [subset_iff_filterInl_and_filterInr, filterInr_mapInl_union_mapInr] at hs
        exact mem_filter.mpr ⟨mem_univ _, hs.2⟩
      rw [← hQ0, mul_zero]
      exact hlhs0
    · have hwc : IsLocalStochastic (condPadWeight w p₀ S₀) p :=
        isLocalStochastic_condPadWeight hw hQpos
      have hP₀_le : ∑ Φ with S₀ ⊆ filterInr Φ, w Φ ≤ Q₀ := by
        have hEq : (univ.filter fun Φ : Finset (Loc ⊕ Loc₀) => S₀ ⊆ filterInr Φ) =
            univ.filter fun Φ => (mapInr S₀ : Finset (Loc ⊕ Loc₀)) ⊆ Φ := by
          ext Φ
          simp only [mem_filter, mem_univ, true_and, subset_iff_filterInl_and_filterInr]
          have h1 : filterInl (mapInr S₀ : Finset (Loc ⊕ Loc₀)) = ∅ := by ext a; simp
          have h2 : filterInr (mapInr S₀ : Finset (Loc ⊕ Loc₀)) = S₀ := by ext b; simp
          simp [h1, h2]
        rw [hEq]
        have hbound := hw.sum_superset_le (mapInr S₀ : Finset (Loc ⊕ Loc₀))
        simpa [mapInr, Q₀] using hbound
      have hslack : 0 ≤ 1 - (∑ Φ with S₀ ⊆ filterInr Φ, w Φ) / Q₀ := by
        rw [sub_nonneg, div_le_one hQpos]; exact hP₀_le
      have hle : (1 / Q₀) * ∑ Φ with R.flag (filterInl Φ) = false ∧
            S ⊆ mapInl (R.mapPath (filterInl Φ)) ∪ mapInr (filterInr Φ), w Φ ≤
          ∑ Φ₁ with R.flag Φ₁ = false ∧ S' ⊆ R.mapPath Φ₁, condPadWeight w p₀ S₀ Φ₁ := by
        have hfib : ∑ Φ with R.flag (filterInl Φ) = false ∧
              S ⊆ mapInl (R.mapPath (filterInl Φ)) ∪ mapInr (filterInr Φ), w Φ =
            ∑ Φ₁ with R.flag Φ₁ = false ∧ S' ⊆ R.mapPath Φ₁,
              ∑ Φ with filterInl Φ = Φ₁ ∧ S₀ ⊆ filterInr Φ, w Φ := by
          rw [← sum_fiberwise_of_maps_to (g := filterInl)
            (s := univ.filter fun Φ : Finset (Loc ⊕ Loc₀) =>
              R.flag (filterInl Φ) = false ∧
                S ⊆ mapInl (R.mapPath (filterInl Φ)) ∪ mapInr (filterInr Φ))
            (t := univ.filter fun Φ₁ : Finset Loc => R.flag Φ₁ = false ∧ S' ⊆ R.mapPath Φ₁)
            (fun Φ hΦ => by
              obtain ⟨hf, hs⟩ := (mem_filter.mp hΦ).2
              rw [subset_iff_filterInl_and_filterInr, filterInl_mapInl_union_mapInr] at hs
              exact mem_filter.mpr ⟨mem_univ _, hf, hs.1⟩) w]
          refine sum_congr rfl fun Φ₁ hΦ₁ => ?_
          congr 1; ext Φ
          simp only [mem_filter, mem_univ, true_and, subset_iff_filterInl_and_filterInr,
            filterInl_mapInl_union_mapInr, filterInr_mapInl_union_mapInr]
          constructor
          · rintro ⟨⟨_, _, h2⟩, rfl⟩; exact ⟨rfl, h2⟩
          · rintro ⟨rfl, h2⟩
            obtain ⟨hf, h1⟩ := (mem_filter.mp hΦ₁).2
            exact ⟨⟨hf, h1, h2⟩, rfl⟩
        rw [hfib, mul_sum]
        refine sum_le_sum fun Φ₁ _ => ?_
        unfold condPadWeight
        dsimp only
        have hif : 0 ≤ (if Φ₁ = ∅ then 1 - (∑ Φ with S₀ ⊆ filterInr Φ, w Φ) / Q₀ else 0) := by
          split_ifs
          · exact hslack
          · exact le_rfl
        linarith
      have hR := R.superset_le hwc S'
      have hstep := hle.trans hR
      have hmul := mul_le_mul_of_nonneg_right hstep (le_of_lt hQpos)
      have hQne : Q₀ ≠ 0 := ne_of_gt hQpos
      have hlhs_eq : (1 / Q₀) * (∑ Φ with R.flag (filterInl Φ) = false ∧
          S ⊆ mapInl (R.mapPath (filterInl Φ)) ∪ mapInr (filterInr Φ), w Φ) * Q₀ =
          ∑ Φ with R.flag (filterInl Φ) = false ∧
            S ⊆ mapInl (R.mapPath (filterInl Φ)) ∪ mapInr (filterInr Φ), w Φ := by
        field_simp
      rwa [hlhs_eq] at hmul

/-- **Extension rule** (Tamiya–Koashi–Yamasaki, arXiv:2411.03683v2, Lemma 15):
if `(C, p)` is `δ`-reducible to `(C', q)`, then composing both with any disjoint incomplete
circuit `C₀` (with rates `p₀`) via any semantic combiner `combine` preserves `δ`-reducibility
under arbitrarily correlated joint local stochastic noise on `Loc ⊕ Loc₀`. -/
def extend {C : IncompleteCircuit Loc Sem} {C' : IncompleteCircuit Loc' Sem}
    {p : Loc → ℝ} {q : Loc' → ℝ} {δ : ℝ} (R : DeltaReduction C C' p q δ)
    (combine : Sem → Sem₀ → SemOut) (C₀ : IncompleteCircuit Loc₀ Sem₀) (p₀ : Loc₀ → ℝ) :
    DeltaReduction (C.compose combine C₀) (C'.compose combine C₀)
      (Sum.elim p p₀) (Sum.elim q p₀) δ :=
  R.extend_of_sim p₀ (C.compose combine C₀) (C'.compose combine C₀) fun {Φ} hflag ⟨r₁, r₀⟩ => by
    obtain ⟨r₁', hr₁'⟩ := R.sim hflag r₁
    let hL : filterInl (mapInl (R.mapPath (filterInl Φ)) ∪ mapInr (filterInr Φ)) =
        R.mapPath (filterInl Φ) := filterInl_mapInl_union_mapInr _ _
    let hR : filterInr (mapInl (R.mapPath (filterInl Φ)) ∪ mapInr (filterInr Φ)) =
        filterInr Φ := filterInr_mapInl_union_mapInr _ _
    refine ⟨(hL.symm ▸ r₁', hR.symm ▸ r₀), ?_⟩
    change combine (C'.sem (hL.symm ▸ r₁')) (C₀.sem (hR.symm ▸ r₀)) =
      combine (C.sem r₁) (C₀.sem r₀)
    rw [C'.sem_cast, C₀.sem_cast, hr₁']

/-- Reindex locations of an incomplete circuit along an equivalence `e : Loc₁ ≃ Loc₂`. -/
def reindexCircuit {Loc₁ Loc₂ Sem : Type*} [DecidableEq Loc₁] [DecidableEq Loc₂]
    (e : Loc₁ ≃ Loc₂) (C : IncompleteCircuit Loc₂ Sem) : IncompleteCircuit Loc₁ Sem where
  Real Φ := C.Real (Φ.map e.toEmbedding)
  sem r := C.sem r
  ideal := C.ideal
  sem_empty r := C.sem_eq_ideal r (by simp)

/-- `0`-reducibility across a location relabeling `e : Loc₁ ≃ Loc₂`. -/
def ofEquiv {Loc₁ Loc₂ Sem : Type*} [Fintype Loc₁] [DecidableEq Loc₁]
    [Fintype Loc₂] [DecidableEq Loc₂] (e : Loc₁ ≃ Loc₂)
    (C : IncompleteCircuit Loc₂ Sem) (p : Loc₂ → ℝ) :
    DeltaReduction (reindexCircuit e C) C (p ∘ e) p 0 where
  flag _ := false
  mapPath Φ := Φ.map e.toEmbedding
  sim _ r := ⟨r, rfl⟩
  flag_le _ := by simp
  superset_le {w} hw S₂ := by
    let S₁ : Finset Loc₁ := S₂.map e.symm.toEmbedding
    have hsub : ∀ Φ : Finset Loc₁, S₂ ⊆ Φ.map e.toEmbedding ↔ S₁ ⊆ Φ := fun Φ => by
      constructor
      · intro h a ha
        obtain ⟨b, hb, rfl⟩ := mem_map.mp ha
        have hb' := h hb
        obtain ⟨a', ha', heq⟩ := mem_map.mp hb'
        have : e.symm b = a' := by rw [← heq]; exact e.symm_apply_apply a'
        change e.symm b ∈ Φ
        rwa [this]
      · intro h b hb
        refine mem_map.mpr ⟨e.symm b, h (mem_map.mpr ⟨b, hb, rfl⟩), e.apply_symm_apply b⟩
    have hEq : ∑ Φ with false = false ∧ S₂ ⊆ Φ.map e.toEmbedding, w Φ =
        ∑ Φ with S₁ ⊆ Φ, w Φ := by
      congr 1; ext Φ; simp [hsub Φ]
    rw [hEq]
    have hbound := hw.sum_superset_le S₁
    have hprod : ∏ a ∈ S₁, (p ∘ e) a = ∏ b ∈ S₂, p b := by
      simp [S₁]
    rwa [hprod] at hbound

/-- Inverse `0`-reducibility across a location relabeling `e : Loc₁ ≃ Loc₂`. -/
def ofEquivSymm {Loc₁ Loc₂ Sem : Type*} [Fintype Loc₁] [DecidableEq Loc₁]
    [Fintype Loc₂] [DecidableEq Loc₂] (e : Loc₁ ≃ Loc₂)
    (C : IncompleteCircuit Loc₂ Sem) (p : Loc₂ → ℝ) :
    DeltaReduction C (reindexCircuit e C) p (p ∘ e) 0 where
  flag _ := false
  mapPath Φ := Φ.map e.symm.toEmbedding
  sim {Φ} _ r := by
    have h : (Φ.map e.symm.toEmbedding).map e.toEmbedding = Φ := by ext b; simp
    let r' : C.Real ((Φ.map e.symm.toEmbedding).map e.toEmbedding) := h.symm ▸ r
    exact ⟨r', C.sem_cast h.symm r⟩
  flag_le _ := by simp
  superset_le {w} hw S₁ := by
    let S₂ : Finset Loc₂ := S₁.map e.toEmbedding
    have hsub : ∀ Φ : Finset Loc₂, S₁ ⊆ Φ.map e.symm.toEmbedding ↔ S₂ ⊆ Φ := fun Φ => by
      constructor
      · intro h b hb
        obtain ⟨a, ha, rfl⟩ := mem_map.mp hb
        have ha' := h ha
        obtain ⟨b', hb', heq⟩ := mem_map.mp ha'
        have : e a = b' := by rw [← heq]; exact e.apply_symm_apply b'
        change e a ∈ Φ
        rwa [this]
      · intro h a ha
        refine mem_map.mpr ⟨e a, h (mem_map.mpr ⟨a, ha, rfl⟩), e.symm_apply_apply a⟩
    have hEq : ∑ Φ with false = false ∧ S₁ ⊆ Φ.map e.symm.toEmbedding, w Φ =
        ∑ Φ with S₂ ⊆ Φ, w Φ := by
      congr 1; ext Φ; simp [hsub Φ]
    rw [hEq]
    have hbound := hw.sum_superset_le S₂
    have hprod : ∏ b ∈ S₂, p b = ∏ a ∈ S₁, (p ∘ e) a := by
      simp [S₂]
    rwa [hprod] at hbound

/-- Left extension rule: extending on the left by a disjoint incomplete circuit `C₀` preserves
`δ`-reducibility. -/
def extend_left {C : IncompleteCircuit Loc Sem} {C' : IncompleteCircuit Loc' Sem}
    {p : Loc → ℝ} {q : Loc' → ℝ} {δ : ℝ} (R : DeltaReduction C C' p q δ)
    (combine : Sem₀ → Sem → SemOut) (C₀ : IncompleteCircuit Loc₀ Sem₀) (p₀ : Loc₀ → ℝ) :
    DeltaReduction (C₀.compose combine C) (C₀.compose combine C')
      (Sum.elim p₀ p) (Sum.elim p₀ q) δ := by
  let sw1 : Loc ⊕ Loc₀ ≃ Loc₀ ⊕ Loc := Equiv.sumComm Loc Loc₀
  let sw2 : Loc' ⊕ Loc₀ ≃ Loc₀ ⊕ Loc' := Equiv.sumComm Loc' Loc₀
  let combine' : Sem → Sem₀ → SemOut := fun s s₀ => combine s₀ s
  have hL : DeltaReduction (C₀.compose combine C) (C.compose combine' C₀)
      (Sum.elim p₀ p) (Sum.elim p p₀) 0 :=
    { flag := fun _ => false
      mapPath := fun Φ => Φ.map sw1.symm.toEmbedding
      sim := fun {Φ} _ ⟨r₀, r⟩ => by
        have h1 : filterInl (Φ.map sw1.symm.toEmbedding) = filterInr Φ := by ext a; simp [sw1]
        have h2 : filterInr (Φ.map sw1.symm.toEmbedding) = filterInl Φ := by ext b; simp [sw1]
        refine ⟨(h1.symm ▸ r, h2.symm ▸ r₀), ?_⟩
        change combine (C₀.sem (h2.symm ▸ r₀)) (C.sem (h1.symm ▸ r)) =
          combine (C₀.sem r₀) (C.sem r)
        rw [C₀.sem_cast, C.sem_cast]
      flag_le := fun _ => by simp
      superset_le := fun {w} hw S => by
        have hsub : ∀ Φ : Finset (Loc₀ ⊕ Loc),
            S ⊆ Φ.map sw1.symm.toEmbedding ↔ S.map sw1.toEmbedding ⊆ Φ := fun Φ => by
          constructor
          · intro h x hx
            obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
            obtain ⟨x', hx', heq⟩ := mem_map.mp (h hy)
            have : sw1 y = x' := by rw [← heq]; exact sw1.apply_symm_apply x'
            change sw1 y ∈ Φ
            rwa [this]
          · intro h y hy
            exact mem_map.mpr ⟨sw1 y, h (mem_map.mpr ⟨y, hy, rfl⟩), sw1.symm_apply_apply y⟩
        have hEq : ∑ Φ with false = false ∧ S ⊆ Φ.map sw1.symm.toEmbedding, w Φ =
            ∑ Φ with S.map sw1.toEmbedding ⊆ Φ, w Φ := by
          congr 1; ext Φ; simp [hsub Φ]
        rw [hEq]
        have hbound := hw.sum_superset_le (S.map sw1.toEmbedding)
        have hprod : ∏ x ∈ S.map sw1.toEmbedding, Sum.elim p₀ p x =
            ∏ y ∈ S, Sum.elim p p₀ y := by
          rw [prod_map]
          refine prod_congr rfl fun y _ => ?_
          cases y <;> rfl
        rwa [hprod] at hbound }
  have hR : DeltaReduction (C'.compose combine' C₀) (C₀.compose combine C')
      (Sum.elim q p₀) (Sum.elim p₀ q) 0 :=
    { flag := fun _ => false
      mapPath := fun Φ => Φ.map sw2.toEmbedding
      sim := fun {Φ} _ ⟨r', r₀⟩ => by
        have h1 : filterInl (Φ.map sw2.toEmbedding) = filterInr Φ := by ext b; simp [sw2]
        have h2 : filterInr (Φ.map sw2.toEmbedding) = filterInl Φ := by ext a; simp [sw2]
        refine ⟨(h1.symm ▸ r₀, h2.symm ▸ r'), ?_⟩
        change combine (C₀.sem (h1.symm ▸ r₀)) (C'.sem (h2.symm ▸ r')) =
          combine (C₀.sem r₀) (C'.sem r')
        rw [C₀.sem_cast, C'.sem_cast]
      flag_le := fun _ => by simp
      superset_le := fun {w} hw S => by
        have hsub : ∀ Φ : Finset (Loc' ⊕ Loc₀),
            S ⊆ Φ.map sw2.toEmbedding ↔ S.map sw2.symm.toEmbedding ⊆ Φ := fun Φ => by
          constructor
          · intro h x hx
            obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
            obtain ⟨x', hx', heq⟩ := mem_map.mp (h hy)
            have : sw2.symm y = x' := by rw [← heq]; exact sw2.symm_apply_apply x'
            change sw2.symm y ∈ Φ
            rwa [this]
          · intro h y hy
            exact mem_map.mpr ⟨sw2.symm y, h (mem_map.mpr ⟨y, hy, rfl⟩), sw2.apply_symm_apply y⟩
        have hEq : ∑ Φ with false = false ∧ S ⊆ Φ.map sw2.toEmbedding, w Φ =
            ∑ Φ with S.map sw2.symm.toEmbedding ⊆ Φ, w Φ := by
          congr 1; ext Φ; simp [hsub Φ]
        rw [hEq]
        have hbound := hw.sum_superset_le (S.map sw2.symm.toEmbedding)
        have hprod : ∏ x ∈ S.map sw2.symm.toEmbedding, Sum.elim q p₀ x =
            ∏ y ∈ S, Sum.elim p₀ q y := by
          rw [prod_map]
          refine prod_congr rfl fun y _ => ?_
          cases y <;> rfl
        rwa [hprod] at hbound }
  have hmid := R.extend combine' C₀ p₀
  have htot := (hL.trans hmid).trans hR
  simpa only [zero_add, add_zero] using htot

/-- Parallel composition of two reductions: reducing `C₁` by `δ₁` and `C₂` by `δ₂` reduces their
composition `C₁.compose combine C₂` by `δ₁ + δ₂` under arbitrarily correlated joint noise. -/
def parallel {Loc₁ Loc₁' Loc₂ Loc₂' Sem₁ Sem₂ SemOut : Type*}
    [Fintype Loc₁] [DecidableEq Loc₁] [Fintype Loc₁'] [DecidableEq Loc₁']
    [Fintype Loc₂] [DecidableEq Loc₂] [Fintype Loc₂'] [DecidableEq Loc₂']
    {C₁ : IncompleteCircuit Loc₁ Sem₁} {C₁' : IncompleteCircuit Loc₁' Sem₁}
    {C₂ : IncompleteCircuit Loc₂ Sem₂} {C₂' : IncompleteCircuit Loc₂' Sem₂}
    {p₁ : Loc₁ → ℝ} {q₁ : Loc₁' → ℝ} {p₂ : Loc₂ → ℝ} {q₂ : Loc₂' → ℝ} {δ₁ δ₂ : ℝ}
    (combine : Sem₁ → Sem₂ → SemOut)
    (R₁ : DeltaReduction C₁ C₁' p₁ q₁ δ₁) (R₂ : DeltaReduction C₂ C₂' p₂ q₂ δ₂) :
    DeltaReduction (C₁.compose combine C₂) (C₁'.compose combine C₂')
      (Sum.elim p₁ p₂) (Sum.elim q₁ q₂) (δ₁ + δ₂) :=
  (R₁.extend combine C₂ p₂).trans (R₂.extend_left combine C₁' q₁)

end Extension

/-! ### Part 5: Condition for reducibility (TKY Lemma 16) -/

section Condition

variable {Loc Loc' Sem : Type*} [Fintype Loc] [DecidableEq Loc]
  [Fintype Loc'] [DecidableEq Loc']

/-- **Condition for reducibility** (Tamiya–Koashi–Yamasaki, arXiv:2411.03683v2, Lemma 16):
a failure flag `flag`, a fault-path map `mapPath`, and normal-branch simulation `sim` yield a
`DeltaReduction` whenever:
1. every failing fault path contains a member of `failFamily` whose rate-product sum is at
   most `δ`, and
2. on every normal fault path (`flag Φ = false`), the mapped locations `mapPath Φ` admit pairwise
   disjoint witnesses in `malignant L` whose rate-product sum is at most `q L`. -/
def ofWitness {C : IncompleteCircuit Loc Sem} {C' : IncompleteCircuit Loc' Sem}
    {p : Loc → ℝ} {q : Loc' → ℝ} {δ : ℝ}
    (flag : Finset Loc → Bool) (mapPath : Finset Loc → Finset Loc')
    (sim : ∀ {Φ : Finset Loc}, flag Φ = false → ∀ r : C.Real Φ,
      ∃ r' : C'.Real (mapPath Φ), C'.sem r' = C.sem r)
    (failFamily : Finset (Finset Loc))
    (hfail : ∀ Φ, flag Φ = true → ∃ S ∈ failFamily, S ⊆ Φ)
    (hδ : ∑ S ∈ failFamily, ∏ l ∈ S, p l ≤ δ)
    (malignant : Loc' → Finset (Finset Loc))
    (hwit : ∀ Φ, flag Φ = false → ∃ g : Loc' → Finset Loc,
      (∀ L ∈ mapPath Φ, g L ∈ malignant L ∧ g L ⊆ Φ) ∧
      ∀ L ∈ mapPath Φ, ∀ L' ∈ mapPath Φ, L ≠ L' → Disjoint (g L) (g L'))
    (hq : ∀ L, ∑ S ∈ malignant L, ∏ l ∈ S, p l ≤ q L) :
    DeltaReduction C C' p q δ where
  flag := flag
  mapPath := mapPath
  sim := sim
  flag_le hw :=
    (hw.sum_le_sum_of_exists_subset (fun Φ => flag Φ = true) failFamily hfail).trans hδ
  superset_le hw S' := by
    have h1 := hw.sum_le_prod_of_disjoint_witness S' malignant
      (fun Φ => flag Φ = false ∧ S' ⊆ mapPath Φ) (fun Φ ⟨hf, hS⟩ => by
        obtain ⟨g, hg, hd⟩ := hwit Φ hf
        exact ⟨g, fun L hL => hg L (hS hL),
          fun L hL L' hL' hne => hd L (hS hL) L' (hS hL') hne⟩)
    refine h1.trans (prod_le_prod₀ (fun L _ => ?_) (fun L _ => hq L))
    exact sum_nonneg fun S _ => prod_nonneg fun l _ => hw.rate_nonneg l

/-- **Partitioned two-rate condition for reducibility** (Tamiya–Koashi–Yamasaki,
arXiv:2411.03683v2, Lemma 16, partitioned location set `C₁ ⊔ C₂` with upper bounds `p₁, p₂`):
when `Loc = Loc₁ ⊕ Loc₂` carries rates bounded by `p₁` on `Loc₁` and `p₂` on `Loc₂`, the
failure and reduced-rate conditions are certified by the explicit two-variable polynomials
`∑ S, p₁ ^ #(filterInl S) * p₂ ^ #(filterInr S)`. -/
def ofPartition {Loc₁ Loc₂ Loc' Sem : Type*}
    [Fintype Loc₁] [DecidableEq Loc₁] [Fintype Loc₂] [DecidableEq Loc₂]
    [Fintype Loc'] [DecidableEq Loc']
    {C : IncompleteCircuit (Loc₁ ⊕ Loc₂) Sem} {C' : IncompleteCircuit Loc' Sem}
    {p : Loc₁ ⊕ Loc₂ → ℝ} {p₁ p₂ : ℝ} {q : Loc' → ℝ} {δ : ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp₁ : ∀ a, p (Sum.inl a) ≤ p₁) (hp₂ : ∀ b, p (Sum.inr b) ≤ p₂)
    (flag : Finset (Loc₁ ⊕ Loc₂) → Bool) (mapPath : Finset (Loc₁ ⊕ Loc₂) → Finset Loc')
    (sim : ∀ {Φ}, flag Φ = false → ∀ r : C.Real Φ,
      ∃ r' : C'.Real (mapPath Φ), C'.sem r' = C.sem r)
    (failFamily : Finset (Finset (Loc₁ ⊕ Loc₂)))
    (hfail : ∀ Φ, flag Φ = true → ∃ S ∈ failFamily, S ⊆ Φ)
    (hδ : ∑ S ∈ failFamily, p₁ ^ (filterInl S).card * p₂ ^ (filterInr S).card ≤ δ)
    (malignant : Loc' → Finset (Finset (Loc₁ ⊕ Loc₂)))
    (hwit : ∀ Φ, flag Φ = false → ∃ g : Loc' → Finset (Loc₁ ⊕ Loc₂),
      (∀ L ∈ mapPath Φ, g L ∈ malignant L ∧ g L ⊆ Φ) ∧
      ∀ L ∈ mapPath Φ, ∀ L' ∈ mapPath Φ, L ≠ L' → Disjoint (g L) (g L'))
    (hq : ∀ L, ∑ S ∈ malignant L, p₁ ^ (filterInl S).card * p₂ ^ (filterInr S).card ≤ q L) :
    DeltaReduction C C' p q δ := by
  have hprod : ∀ S : Finset (Loc₁ ⊕ Loc₂),
      ∏ x ∈ S, p x ≤ p₁ ^ (filterInl S).card * p₂ ^ (filterInr S).card := fun S => by
    have hEq : (fun x => p x) = Sum.elim (fun a => p (Sum.inl a)) (fun b => p (Sum.inr b)) := by
      funext x; cases x <;> rfl
    rw [hEq]
    exact prod_sum_elim_le_pow (fun a => hp0 _) (fun b => hp0 _) hp₁ hp₂ S
  exact ofWitness flag mapPath sim failFamily hfail
    ((sum_le_sum fun S _ => hprod S).trans hδ)
    malignant hwit
    (fun L => (sum_le_sum fun S _ => hprod S).trans (hq L))

/-- **Threshold condition for reducibility**: when failure requires more than `t` faults inside a
region `R` of size at most `A` (with rates `≤ p₀` on `R`), the failure probability is bounded by
`A.choose (t + 1) * p₀ ^ (t + 1)`. -/
def ofThreshold {C : IncompleteCircuit Loc Sem} {C' : IncompleteCircuit Loc' Sem}
    {p : Loc → ℝ} {q : Loc' → ℝ}
    (flag : Finset Loc → Bool) (mapPath : Finset Loc → Finset Loc')
    (sim : ∀ {Φ : Finset Loc}, flag Φ = false → ∀ r : C.Real Φ,
      ∃ r' : C'.Real (mapPath Φ), C'.sem r' = C.sem r)
    (R : Finset Loc) (t A : ℕ) (hA : R.card ≤ A) {p₀ : ℝ} (hp₀0 : 0 ≤ p₀)
    (hp₀ : ∀ l ∈ R, p l ≤ p₀)
    (hfail : ∀ Φ, flag Φ = true → t < (Φ ∩ R).card)
    (malignant : Loc' → Finset (Finset Loc))
    (hwit : ∀ Φ, flag Φ = false → ∃ g : Loc' → Finset Loc,
      (∀ L ∈ mapPath Φ, g L ∈ malignant L ∧ g L ⊆ Φ) ∧
      ∀ L ∈ mapPath Φ, ∀ L' ∈ mapPath Φ, L ≠ L' → Disjoint (g L) (g L'))
    (hq : ∀ L, ∑ S ∈ malignant L, ∏ l ∈ S, p l ≤ q L) :
    DeltaReduction C C' p q ((A.choose (t + 1) : ℝ) * p₀ ^ (t + 1)) where
  flag := flag
  mapPath := mapPath
  sim := sim
  flag_le {w} hw := by
    have h1 : ∑ Φ with flag Φ = true, w Φ ≤ ∑ Φ with t < (Φ ∩ R).card, w Φ :=
      sum_le_sum_of_subset_of_nonneg
        (fun Φ hΦ => mem_filter.mpr ⟨mem_univ _, hfail Φ (mem_filter.mp hΦ).2⟩)
        (fun Φ _ _ => hw.nonneg Φ)
    have h2 := hw.sum_card_inter_le R t hp₀
    have h3 : (R.card.choose (t + 1) : ℝ) * p₀ ^ (t + 1) ≤
        (A.choose (t + 1) : ℝ) * p₀ ^ (t + 1) := by
      gcongr
    exact h1.trans (h2.trans h3)
  superset_le {w} hw S' := by
    have h1 := hw.sum_le_prod_of_disjoint_witness S' malignant
      (fun Φ => flag Φ = false ∧ S' ⊆ mapPath Φ) (fun Φ ⟨hf, hS⟩ => by
        obtain ⟨g, hg, hd⟩ := hwit Φ hf
        exact ⟨g, fun L hL => hg L (hS hL),
          fun L hL L' hL' hne => hd L (hS hL) L' (hS hL') hne⟩)
    refine h1.trans (prod_le_prod₀ (fun L _ => ?_) (fun L _ => hq L))
    exact sum_nonneg fun S _ => prod_nonneg fun l _ => hw.rate_nonneg l

end Condition

end DeltaReduction

/-! ### Part 6: `DeltaReduces` calculus (reflexivity, transitivity, chaining, extension) -/

namespace DeltaReduces

variable {Loc Loc' Loc'' Loc₀ Sem Sem₀ SemOut : Type*}
  [Fintype Loc] [DecidableEq Loc]
  [Fintype Loc'] [DecidableEq Loc']
  [Fintype Loc''] [DecidableEq Loc'']
  [Fintype Loc₀] [DecidableEq Loc₀]

/-- Every incomplete circuit is `0`-reducible to itself. -/
theorem refl (C : IncompleteCircuit Loc Sem) (p : Loc → ℝ) :
    DeltaReduces C C p p 0 :=
  ⟨DeltaReduction.refl C p⟩

/-- Monotonicity of `DeltaReduces` in source rates, target rates, and failure probability `δ`. -/
theorem mono {C : IncompleteCircuit Loc Sem} {C' : IncompleteCircuit Loc' Sem}
    {p p₁ : Loc → ℝ} {q q₁ : Loc' → ℝ} {δ δ₁ : ℝ}
    (h : DeltaReduces C C' p q δ) (hp : ∀ l, p₁ l ≤ p l)
    (hq : ∀ l', q l' ≤ q₁ l') (hδ : δ ≤ δ₁) :
    DeltaReduces C C' p₁ q₁ δ₁ :=
  let ⟨R⟩ := h; ⟨R.mono hp hq hδ⟩

/-- **Transitive rule** (Tamiya–Koashi–Yamasaki, arXiv:2411.03683v2, Lemma 14):
`δ₁`-reducibility followed by `δ₂`-reducibility yields `(δ₁ + δ₂)`-reducibility. -/
theorem trans {C₁ : IncompleteCircuit Loc Sem} {C₂ : IncompleteCircuit Loc' Sem}
    {C₃ : IncompleteCircuit Loc'' Sem} {p : Loc → ℝ} {q : Loc' → ℝ} {r : Loc'' → ℝ}
    {δ₁ δ₂ : ℝ} (h₁ : DeltaReduces C₁ C₂ p q δ₁) (h₂ : DeltaReduces C₂ C₃ q r δ₂) :
    DeltaReduces C₁ C₃ p r (δ₁ + δ₂) :=
  let ⟨R₁⟩ := h₁; let ⟨R₂⟩ := h₂; ⟨R₁.trans R₂⟩

/-- **Finite chaining of partial reductions**: `L` consecutive reductions `C m → C (m + 1)` with
failure probabilities `δ m` compose to a reduction `C 0 → C L` with total failure probability
`∑ m ∈ range L, δ m`. -/
theorem chain {LocF : ℕ → Type*} [∀ m, Fintype (LocF m)] [∀ m, DecidableEq (LocF m)]
    (C : ∀ m, IncompleteCircuit (LocF m) Sem) (p : ∀ m, LocF m → ℝ) (δ : ℕ → ℝ) :
    ∀ L : ℕ, (∀ m < L, DeltaReduces (C m) (C (m + 1)) (p m) (p (m + 1)) (δ m)) →
      DeltaReduces (C 0) (C L) (p 0) (p L) (∑ m ∈ range L, δ m)
  | 0, _ => by simpa using DeltaReduces.refl (C 0) (p 0)
  | L + 1, h => by
      rw [sum_range_succ]
      exact (DeltaReduces.chain C p δ L fun m hm => h m (by omega)).trans (h L (by omega))

/-- **Extension rule** (Tamiya–Koashi–Yamasaki, arXiv:2411.03683v2, Lemma 15): composing both
sides of a `δ`-reduction on the right with a disjoint incomplete circuit `C₀` preserves
`δ`-reducibility under arbitrarily correlated joint noise. -/
theorem extend {C : IncompleteCircuit Loc Sem} {C' : IncompleteCircuit Loc' Sem}
    {p : Loc → ℝ} {q : Loc' → ℝ} {δ : ℝ} (h : DeltaReduces C C' p q δ)
    (combine : Sem → Sem₀ → SemOut) (C₀ : IncompleteCircuit Loc₀ Sem₀) (p₀ : Loc₀ → ℝ) :
    DeltaReduces (C.compose combine C₀) (C'.compose combine C₀)
      (Sum.elim p p₀) (Sum.elim q p₀) δ :=
  let ⟨R⟩ := h; ⟨R.extend combine C₀ p₀⟩

/-- Left extension rule: composing both sides on the left with a disjoint incomplete circuit `C₀`
preserves `δ`-reducibility under arbitrarily correlated joint noise. -/
theorem extend_left {C : IncompleteCircuit Loc Sem} {C' : IncompleteCircuit Loc' Sem}
    {p : Loc → ℝ} {q : Loc' → ℝ} {δ : ℝ} (h : DeltaReduces C C' p q δ)
    (combine : Sem₀ → Sem → SemOut) (C₀ : IncompleteCircuit Loc₀ Sem₀) (p₀ : Loc₀ → ℝ) :
    DeltaReduces (C₀.compose combine C) (C₀.compose combine C')
      (Sum.elim p₀ p) (Sum.elim p₀ q) δ :=
  let ⟨R⟩ := h; ⟨R.extend_left combine C₀ p₀⟩

/-- Parallel reduction of two disjoint subcircuits adds their failure probabilities. -/
theorem parallel {Loc₁ Loc₁' Loc₂ Loc₂' Sem₁ Sem₂ SemOut : Type*}
    [Fintype Loc₁] [DecidableEq Loc₁] [Fintype Loc₁'] [DecidableEq Loc₁']
    [Fintype Loc₂] [DecidableEq Loc₂] [Fintype Loc₂'] [DecidableEq Loc₂']
    {C₁ : IncompleteCircuit Loc₁ Sem₁} {C₁' : IncompleteCircuit Loc₁' Sem₁}
    {C₂ : IncompleteCircuit Loc₂ Sem₂} {C₂' : IncompleteCircuit Loc₂' Sem₂}
    {p₁ : Loc₁ → ℝ} {q₁ : Loc₁' → ℝ} {p₂ : Loc₂ → ℝ} {q₂ : Loc₂' → ℝ} {δ₁ δ₂ : ℝ}
    (combine : Sem₁ → Sem₂ → SemOut)
    (h₁ : DeltaReduces C₁ C₁' p₁ q₁ δ₁) (h₂ : DeltaReduces C₂ C₂' p₂ q₂ δ₂) :
    DeltaReduces (C₁.compose combine C₂) (C₁'.compose combine C₂')
      (Sum.elim p₁ p₂) (Sum.elim q₁ q₂) (δ₁ + δ₂) :=
  let ⟨R₁⟩ := h₁; let ⟨R₂⟩ := h₂; ⟨R₁.parallel combine R₂⟩

end DeltaReduces

/-! ### Part 7: Reducibility of rectangles (TKY Lemma 17) -/

/-- Fault-tolerance data for a **rectangle** `Rec` on incoming residual locations `LocIn` and
gadget/EC locations `LocGad`, reducing to a non-faulty logical rectangle `Rec'` followed by
output residual error locations `LocOut` (Tamiya–Koashi–Yamasaki, arXiv:2411.03683v2,
Lemma 17). -/
structure RectangleReduction {LocIn LocGad LocOut Sem : Type*}
    [Fintype LocIn] [DecidableEq LocIn]
    [Fintype LocGad] [DecidableEq LocGad]
    [Fintype LocOut] [DecidableEq LocOut]
    (Rec : IncompleteCircuit (LocIn ⊕ LocGad) Sem)
    (Rec' : IncompleteCircuit LocOut Sem) where
  /-- Decoding/EC failure flag of the rectangle. -/
  fail : Finset (LocIn ⊕ LocGad) → Bool
  /-- Output residual fault path when decoding succeeds (`fail Φ = false`). -/
  residual : Finset (LocIn ⊕ LocGad) → Finset LocOut
  /-- Semantic equivalence: when decoding succeeds, the noisy rectangle matches the target
  rectangle with residual faults confined to `residual Φ`. -/
  sim : ∀ {Φ : Finset (LocIn ⊕ LocGad)}, fail Φ = false → ∀ r : Rec.Real Φ,
    ∃ r' : Rec'.Real (residual Φ), Rec'.sem r' = Rec.sem r
  /-- Family of fault sets witnessing decoding failure. -/
  failFamily : Finset (Finset (LocIn ⊕ LocGad))
  /-- Every failing fault path contains a witness in `failFamily`. -/
  exists_fail_witness : ∀ Φ, fail Φ = true → ∃ S ∈ failFamily, S ⊆ Φ
  /-- Per-output-location family of local fault sets witnessing residual faults. -/
  resMalignant : LocOut → Finset (Finset (LocIn ⊕ LocGad))
  /-- On every non-failing fault path, residual output faults have pairwise disjoint witnesses. -/
  exists_disjoint_res_witness : ∀ Φ, fail Φ = false →
    ∃ g : LocOut → Finset (LocIn ⊕ LocGad),
      (∀ L ∈ residual Φ, g L ∈ resMalignant L ∧ g L ⊆ Φ) ∧
      ∀ L ∈ residual Φ, ∀ L' ∈ residual Φ, L ≠ L' → Disjoint (g L) (g L')

namespace RectangleReduction

variable {LocIn LocGad LocOut Sem : Type*}
  [Fintype LocIn] [DecidableEq LocIn]
  [Fintype LocGad] [DecidableEq LocGad]
  [Fintype LocOut] [DecidableEq LocOut]
  {Rec : IncompleteCircuit (LocIn ⊕ LocGad) Sem}
  {Rec' : IncompleteCircuit LocOut Sem}

/-- Failure-probability upper bound of a rectangle at input/gadget rates `(pIn, pGad)`. -/
def failRate (R : RectangleReduction Rec Rec') (pIn : LocIn → ℝ) (pGad : LocGad → ℝ) : ℝ :=
  ∑ S ∈ R.failFamily, ∏ x ∈ S, Sum.elim pIn pGad x

/-- Output residual error rate at `L : LocOut` induced by input/gadget rates `(pIn, pGad)`. -/
def resRate (R : RectangleReduction Rec Rec') (pIn : LocIn → ℝ) (pGad : LocGad → ℝ)
    (L : LocOut) : ℝ :=
  ∑ S ∈ R.resMalignant L, ∏ x ∈ S, Sum.elim pIn pGad x

/-- **Circuit reducibility of rectangles** (Tamiya–Koashi–Yamasaki, arXiv:2411.03683v2,
Lemma 17): a fault-tolerant rectangle with incoming rates `pIn` and gadget rates `pGad` is
`failRate`-reducible to the non-faulty target rectangle with residual rates `resRate`. -/
def toDeltaReduction (R : RectangleReduction Rec Rec') (pIn : LocIn → ℝ) (pGad : LocGad → ℝ) :
    DeltaReduction Rec Rec' (Sum.elim pIn pGad) (R.resRate pIn pGad) (R.failRate pIn pGad) :=
  DeltaReduction.ofWitness R.fail R.residual R.sim R.failFamily R.exists_fail_witness le_rfl
    R.resMalignant R.exists_disjoint_res_witness (fun _ => le_rfl)

/-- `DeltaReduces` form of rectangle reducibility (TKY Lemma 17). -/
theorem deltaReduces (R : RectangleReduction Rec Rec') (pIn : LocIn → ℝ) (pGad : LocGad → ℝ) :
    DeltaReduces Rec Rec' (Sum.elim pIn pGad) (R.resRate pIn pGad) (R.failRate pIn pGad) :=
  ⟨R.toDeltaReduction pIn pGad⟩

/-- **Two-rate rectangle reducibility** (TKY Lemma 17 with uniform incoming cap `rIn` and gadget
cap `rGad`): explicit polynomial bounds for both failure probability `δ` and residual rates `q`. -/
theorem deltaReduces_twoRate (R : RectangleReduction Rec Rec')
    {pIn : LocIn → ℝ} {pGad : LocGad → ℝ} {rIn rGad : ℝ} {q : LocOut → ℝ} {δ : ℝ}
    (hpIn0 : ∀ a, 0 ≤ pIn a) (hpGad0 : ∀ b, 0 ≤ pGad b)
    (hpIn : ∀ a, pIn a ≤ rIn) (hpGad : ∀ b, pGad b ≤ rGad)
    (hδ : ∑ S ∈ R.failFamily, rIn ^ (filterInl S).card * rGad ^ (filterInr S).card ≤ δ)
    (hq : ∀ L, ∑ S ∈ R.resMalignant L,
      rIn ^ (filterInl S).card * rGad ^ (filterInr S).card ≤ q L) :
    DeltaReduces Rec Rec' (Sum.elim pIn pGad) q δ :=
  ⟨DeltaReduction.ofPartition
    (fun x => by cases x with | inl a => exact hpIn0 a | inr b => exact hpGad0 b)
    hpIn hpGad R.fail R.residual R.sim R.failFamily R.exists_fail_witness hδ
    R.resMalignant R.exists_disjoint_res_witness hq⟩

/-- **Threshold rectangle reducibility** (TKY Lemma 17, binomial failure bound): when rectangle
failure requires more than `t` faults in a region `E` of at most `A` locations (with rate cap
`p₀`), and each output residual location is witnessed by subsets of size `s` from a neighborhood
of size at most `B`, the rectangle is `(A.choose (t + 1) * p₀ ^ (t + 1))`-reducible with
residual rate `B.choose s * p₀ ^ s`. -/
theorem deltaReduces_threshold (R : RectangleReduction Rec Rec')
    {p : LocIn ⊕ LocGad → ℝ} {p₀ : ℝ} (hp₀0 : 0 ≤ p₀) (hp0 : ∀ x, 0 ≤ p x)
    (hp : ∀ x, p x ≤ p₀) (E : Finset (LocIn ⊕ LocGad)) (t A : ℕ) (hA : E.card ≤ A)
    (hfail : ∀ Φ, R.fail Φ = true → t < (Φ ∩ E).card)
    (N : LocOut → Finset (LocIn ⊕ LocGad)) (s B : ℕ)
    (hN : ∀ L, R.resMalignant L ⊆ (N L).powersetCard s) (hB : ∀ L, (N L).card ≤ B) :
    DeltaReduces Rec Rec' p (fun _ => (B.choose s : ℝ) * p₀ ^ s)
      ((A.choose (t + 1) : ℝ) * p₀ ^ (t + 1)) := by
  refine ⟨DeltaReduction.ofThreshold R.fail R.residual R.sim E t A hA hp₀0
    (fun l _ => hp l) hfail R.resMalignant R.exists_disjoint_res_witness fun L => ?_⟩
  calc ∑ S ∈ R.resMalignant L, ∏ l ∈ S, p l
      ≤ ∑ S ∈ R.resMalignant L, p₀ ^ s := by
        refine sum_le_sum fun S hS => ?_
        have hcard : S.card = s := (mem_powersetCard.mp (hN L hS)).2
        calc ∏ l ∈ S, p l ≤ ∏ _l ∈ S, p₀ :=
              prod_le_prod₀ (fun l _ => hp0 l) (fun l _ => hp l)
          _ = p₀ ^ s := by rw [prod_const, hcard]
    _ = ((R.resMalignant L).card : ℝ) * p₀ ^ s := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (B.choose s : ℝ) * p₀ ^ s := by
        gcongr
        have hle : (R.resMalignant L).card ≤ B.choose s :=
          calc (R.resMalignant L).card ≤ ((N L).powersetCard s).card := card_le_card (hN L)
            _ = (N L).card.choose s := card_powersetCard _ _
            _ ≤ B.choose s := Nat.choose_le_choose s (hB L)
        exact_mod_cast hle

/-- Embedding a rectangle reduction inside any disjoint surrounding circuit `C₀` (combining TKY
Lemmas 15 and 17): the partial reduction of the rectangle preserves local stochasticity across
the entire circuit under arbitrarily correlated noise. -/
theorem extend_deltaReduces {Loc₀ Sem₀ SemOut : Type*} [Fintype Loc₀] [DecidableEq Loc₀]
    (R : RectangleReduction Rec Rec') (combine : Sem → Sem₀ → SemOut)
    (C₀ : IncompleteCircuit Loc₀ Sem₀) (pIn : LocIn → ℝ) (pGad : LocGad → ℝ) (p₀ : Loc₀ → ℝ) :
    DeltaReduces (Rec.compose combine C₀) (Rec'.compose combine C₀)
      (Sum.elim (Sum.elim pIn pGad) p₀) (Sum.elim (R.resRate pIn pGad) p₀)
      (R.failRate pIn pGad) :=
  (R.deltaReduces pIn pGad).extend combine C₀ p₀

end RectangleReduction

/-! ### Part 8: Exact `δ = 0` bridge to `LevelReduction`/`LevelReduces` and closed-circuit bounds -/

section Bridge

variable {Loc₁ Loc₀ Out : Type*} [Fintype Loc₁] [DecidableEq Loc₁]
  [Fintype Loc₀] [DecidableEq Loc₀] [Fintype Out]

/-- Every Gottesman-style `LevelReduction N₁ N₀` is a `0`-reduction (`δ = 0`) of the
corresponding incomplete circuits, with failure flag identically `false` and target rates
`R.rate p`. -/
def LevelReduction.toDeltaReduction {N₁ : NoisyCircuit Loc₁ Out} {N₀ : NoisyCircuit Loc₀ Out}
    (R : LevelReduction N₁ N₀) (p : Loc₁ → ℝ) :
    DeltaReduction N₁.toIncompleteCircuit N₀.toIncompleteCircuit p (R.rate p) 0 where
  flag _ := false
  mapPath := R.bad
  sim _ r := R.sim r
  flag_le _ := by simp
  superset_le {w} hw S := by
    have hEq : (univ.filter fun Φ : Finset Loc₁ => false = false ∧ S ⊆ R.bad Φ) =
        univ.filter fun Φ : Finset Loc₁ => S ⊆ R.bad Φ := by
      ext Φ; simp
    rw [hEq]
    refine hw.sum_le_prod_of_disjoint_witness S R.malignant (fun Φ => S ⊆ R.bad Φ) fun Φ hΦ => ?_
    obtain ⟨g, hg, hd⟩ := R.exists_disjoint_witness Φ
    exact ⟨g, fun L hL => hg L (hΦ hL),
      fun L hL L' hL' hne => hd L (hΦ hL) L' (hΦ hL') hne⟩

/-- Every `LevelReduction N₁ N₀` gives `DeltaReduces` with `δ = 0`. -/
theorem LevelReduction.toDeltaReduces {N₁ : NoisyCircuit Loc₁ Out} {N₀ : NoisyCircuit Loc₀ Out}
    (R : LevelReduction N₁ N₀) (p : Loc₁ → ℝ) :
    DeltaReduces N₁.toIncompleteCircuit N₀.toIncompleteCircuit p (R.rate p) 0 :=
  ⟨R.toDeltaReduction p⟩

/-- Conversely, `0`-reducibility (`δ = 0`) between closed noisy circuits at uniform rates
`(q, q')` implies `LevelReduces I N₁ N₀ q q'` for every finite hidden variable `I`:
Gottesman's `LevelReduces` is recovered as the exact `δ = 0` case of TKY `δ`-reducibility. -/
theorem DeltaReduces.toLevelReduces {I : Type*} [Fintype I]
    {N₁ : NoisyCircuit Loc₁ Out} {N₀ : NoisyCircuit Loc₀ Out} {q q' : ℝ}
    (h : DeltaReduces N₁.toIncompleteCircuit N₀.toIncompleteCircuit
      (fun _ => q) (fun _ => q') 0) :
    LevelReduces I N₁ N₀ q q' := by
  obtain ⟨R⟩ := h
  intro ν hν
  have hw : IsLocalStochastic ν.pathWeight (fun _ => q) := ν.isLocalStochastic_pathWeight.mono hν
  have hflag0 : ∑ Φ with R.flag Φ = true, ν.pathWeight Φ = 0 :=
    le_antisymm (R.flag_le hw) (sum_nonneg fun Φ _ => hw.nonneg Φ)
  have hflag_zero_of : ∀ i : I, R.flag (ν.path i) = true → ν.w i = 0 := fun i hi => by
    have hsum_i : ∑ j with R.flag (ν.path j) = true, ν.w j = 0 := by
      rw [← ν.sum_pathWeight fun Φ => R.flag Φ = true]; exact hflag0
    have hle : ν.w i ≤ ∑ j with R.flag (ν.path j) = true, ν.w j :=
      single_le_sum (fun j _ => ν.w_nonneg j) (mem_filter.mpr ⟨mem_univ i, hi⟩)
    linarith [ν.w_nonneg i]
  have hex : ∃ i₀ : I, R.flag (ν.path i₀) = false := by
    by_contra hall
    push Not at hall
    have h1 : (1 : ℝ) = ∑ i : I, ν.w i := ν.w_sum.symm
    have h0 : ∑ i : I, ν.w i = 0 := sum_eq_zero fun i _ =>
      hflag_zero_of i (Bool.eq_true_of_not_eq_false (hall i))
    linarith
  obtain ⟨i₀, hi₀⟩ := hex
  let r₀ : N₀.Real (R.mapPath (ν.path i₀)) := (R.sim hi₀ (ν.real i₀)).choose
  let path' : I → Finset Loc₀ := fun i =>
    if R.flag (ν.path i) = false then R.mapPath (ν.path i) else R.mapPath (ν.path i₀)
  let real' : ∀ i : I, N₀.Real (path' i) := fun i =>
    if hfi : R.flag (ν.path i) = false then
      (by simp [path', hfi] : R.mapPath (ν.path i) = path' i) ▸ (R.sim hfi (ν.real i)).choose
    else
      (by simp [path', hfi] : R.mapPath (ν.path i₀) = path' i) ▸ r₀
  refine ⟨{
    w := ν.w
    w_nonneg := ν.w_nonneg
    w_sum := ν.w_sum
    path := path'
    real := real'
    rate := fun _ => q'
    sum_superset_le := fun S => by
      have hdrop : ∑ i with S ⊆ path' i, ν.w i =
          ∑ i with R.flag (ν.path i) = false ∧ S ⊆ R.mapPath (ν.path i), ν.w i := by
        rw [sum_filter, sum_filter]
        refine sum_congr rfl fun i _ => ?_
        cases hf : R.flag (ν.path i)
        · simp [path', hf]
        · simp [hflag_zero_of i hf]
      rw [hdrop, ← ν.sum_pathWeight fun Φ => R.flag Φ = false ∧ S ⊆ R.mapPath Φ]
      exact R.superset_le hw S }, ?_, fun _ => le_rfl⟩
  funext x
  unfold AdvNoise.out
  refine sum_congr rfl fun i _ => ?_
  by_cases hfi : R.flag (ν.path i) = false
  · have hreal : N₀.out (real' i) = N₁.out (ν.real i) := by
      simp only [real', hfi, ↓reduceDIte]
      exact (N₀.toIncompleteCircuit.sem_cast _ _).trans (R.sim hfi (ν.real i)).choose_spec
    rw [hreal]
  · have hwi : ν.w i = 0 := hflag_zero_of i (Bool.eq_true_of_not_eq_false hfi)
    rw [hwi, zero_mul, zero_mul]

/-- **Statistical distance bound under `δ`-reducibility**: if a closed noisy circuit `(N₁, p)`
is `δ`-reducible to `(N₀, q)`, then for every adversarial local stochastic noise `ν` on `N₁`
with rates bounded by `p`, the statistical distance from `N₀.ideal` is at most `δ + ∑ L, q L`. -/
theorem DeltaReduces.statDist_out_ideal_le {I : Type*} [Fintype I]
    {N₁ : NoisyCircuit Loc₁ Out} {N₀ : NoisyCircuit Loc₀ Out}
    {p : Loc₁ → ℝ} {q : Loc₀ → ℝ} {δ : ℝ}
    (h : DeltaReduces N₁.toIncompleteCircuit N₀.toIncompleteCircuit p q δ)
    (ν : AdvNoise N₁ I) (hν : ∀ l, ν.rate l ≤ p l) :
    statDist ν.out N₀.ideal ≤ δ + ∑ L, q L := by
  obtain ⟨R⟩ := h
  have hw : IsLocalStochastic ν.pathWeight p := ν.isLocalStochastic_pathWeight.mono hν
  have h1 : statDist ν.out N₀.ideal ≤
      ∑ i with R.flag (ν.path i) = true ∨ (R.mapPath (ν.path i)).Nonempty, ν.w i := by
    refine statDist_mixture_le ν.w_nonneg ν.w_sum
      (fun i => N₁.isProbDist_out (ν.real i)) N₀.isProbDist_ideal
      (fun i => R.flag (ν.path i) = true ∨ (R.mapPath (ν.path i)).Nonempty) fun i hi => ?_
    push Not at hi
    have hflag : R.flag (ν.path i) = false := Bool.eq_false_iff.mpr hi.1
    have hempty : R.mapPath (ν.path i) = ∅ := hi.2
    obtain ⟨r', hr'⟩ := R.sim hflag (ν.real i)
    exact hr'.symm.trans (N₀.out_eq_ideal r' hempty)
  have h2 : ∑ i with R.flag (ν.path i) = true ∨ (R.mapPath (ν.path i)).Nonempty, ν.w i =
      ∑ Φ with R.flag Φ = true ∨ (R.mapPath Φ).Nonempty, ν.pathWeight Φ :=
    (ν.sum_pathWeight fun Φ => R.flag Φ = true ∨ (R.mapPath Φ).Nonempty).symm
  have h3 : ∑ Φ with R.flag Φ = true ∨ (R.mapPath Φ).Nonempty, ν.pathWeight Φ ≤
      (∑ Φ with R.flag Φ = true, ν.pathWeight Φ) +
        ∑ Φ with R.flag Φ = false ∧ (R.mapPath Φ).Nonempty, ν.pathWeight Φ := by
    have hdisj : Disjoint (univ.filter fun Φ : Finset Loc₁ => R.flag Φ = true)
        (univ.filter fun Φ : Finset Loc₁ => R.flag Φ = false ∧ (R.mapPath Φ).Nonempty) := by
      rw [disjoint_left]; intro Φ hA hB
      simp only [mem_filter] at hA hB
      exact Bool.false_ne_true (hB.2.1.symm.trans hA.2)
    rw [← sum_union hdisj]
    refine sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) (fun Φ _ _ => hw.nonneg Φ)
    simp only [mem_filter, mem_univ, true_and, mem_union] at hΦ ⊢
    cases hf : R.flag Φ
    · exact Or.inr ⟨rfl, hΦ.resolve_left (by simp [hf])⟩
    · exact Or.inl rfl
  have h4 : ∑ Φ with R.flag Φ = false ∧ (R.mapPath Φ).Nonempty, ν.pathWeight Φ ≤ ∑ L, q L := by
    have hsub : (univ.filter fun Φ : Finset Loc₁ =>
          R.flag Φ = false ∧ (R.mapPath Φ).Nonempty) ⊆
        univ.biUnion fun L : Loc₀ =>
          univ.filter fun Φ : Finset Loc₁ => R.flag Φ = false ∧ {L} ⊆ R.mapPath Φ := by
      intro Φ hΦ
      obtain ⟨hf, L, hL⟩ := (mem_filter.mp hΦ).2
      exact mem_biUnion.mpr
        ⟨L, mem_univ L, mem_filter.mpr ⟨mem_univ Φ, hf, singleton_subset_iff.mpr hL⟩⟩
    calc ∑ Φ with R.flag Φ = false ∧ (R.mapPath Φ).Nonempty, ν.pathWeight Φ
        ≤ ∑ Φ ∈ univ.biUnion (fun L : Loc₀ =>
            univ.filter fun Φ => R.flag Φ = false ∧ {L} ⊆ R.mapPath Φ), ν.pathWeight Φ :=
          sum_le_sum_of_subset_of_nonneg hsub fun Φ _ _ => hw.nonneg Φ
      _ ≤ ∑ L : Loc₀, ∑ Φ with R.flag Φ = false ∧ {L} ⊆ R.mapPath Φ, ν.pathWeight Φ :=
          sum_biUnion_le_sum_of_nonneg univ _ _ hw.nonneg
      _ ≤ ∑ L : Loc₀, q L := by
          refine sum_le_sum fun L _ => ?_
          simpa using R.superset_le hw {L}
  have h5 : ∑ Φ with R.flag Φ = true, ν.pathWeight Φ ≤ δ := R.flag_le hw
  linarith

/-- **Chained closed-circuit statistical distance bound**: composing `L` consecutive partial
circuit reductions `M 0 → M 1 → … → M L` with failure bounds `δ m` yields
`statDist ν.out (M L).ideal ≤ (∑ m ∈ range L, δ m) + ∑ l, p L l`. -/
theorem DeltaReduces.chain_statDist_out_ideal_le {LocF : ℕ → Type*}
    [∀ m, Fintype (LocF m)] [∀ m, DecidableEq (LocF m)] {I : Type*} [Fintype I]
    (M : ∀ m, NoisyCircuit (LocF m) Out) (p : ∀ m, LocF m → ℝ) (δ : ℕ → ℝ) (L : ℕ)
    (hred : ∀ m < L, DeltaReduces (M m).toIncompleteCircuit (M (m + 1)).toIncompleteCircuit
      (p m) (p (m + 1)) (δ m))
    (ν : AdvNoise (M 0) I) (hν : ∀ l, ν.rate l ≤ p 0 l) :
    statDist ν.out (M L).ideal ≤ (∑ m ∈ range L, δ m) + ∑ l, p L l :=
  (DeltaReduces.chain (fun m => (M m).toIncompleteCircuit) p δ L hred).statDist_out_ideal_le ν hν

end Bridge
