/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.BiasedDirect.KindCover

/-!
# Domination by the errors of separate places

A block of a circuit of parity measurements is disturbed by the errors it brings along and by the
faults at its own locations. Different blocks have different locations, so an event of each block
gives the product of the weights (`BiasedDirect.dom_local_sites`), when the errors that the blocks
bring along are quasi-independent. For one block the basic events are "the errors match the pattern
`p` and the sites of `T` are on" (`BiasedDirect.LocDom`).

The errors that a block of `n` qubits brings along are a mark, for a block disturbed by a fault that
is not dephasing, and the set of its flipped qubits (`BiasedDirect.LErr`). A pattern asks for the
mark, with weight `β`, or for the flips of a set `s` of qubits of a block without mark, with weight
`g λ ^ |s|` (`BiasedDirect.LPat`). The factor `g` appears once for a block and not for every qubit:
it collects the constants of the selections of accepted attempts.

## Main statements

* `BiasedDirect.dom_local_sites`: events of different places have the product of the weights.
* `BiasedDirect.locDom_hits`: every qubit of `s` is flipped, either before or by a new fault.

Source: P. Aliferis and J. Preskill, *Fault-tolerant quantum computation against biased noise*,
arXiv:0710.1301, Section III; P. Aliferis and J. Preskill, *Fibonacci scheme for fault-tolerant
quantum computation*, arXiv:0809.5063, Section III; D. Gottesman, *Surviving as a Quantum Computer
in a Classical World* (draft of 31 March 2026), Section 15.5.
-/

open Finset WeightedCover
open scoped ENNReal

namespace BiasedDirect

/-! ### Separate places -/

section Local

variable {Ω β' τ X P : Type*} {B : β' → Set Ω} {w : β' → ℝ≥0∞}

/-- **Domination at one place**: the basic events are "the errors match the pattern `p` and all
sites of `T` are on", with the product of the weights. -/
def LocDom {σ : Type*} (pt : P → Set Ω) (W : P → ℝ≥0∞) (on : σ → Set Ω) (q : σ → ℝ≥0∞)
    (E : Set Ω) (v : ℝ≥0∞) : Prop :=
  Dom (fun p : P × Finset σ => pt p.1 ∩ Sites on p.2) (fun p => W p.1 * ∏ t ∈ p.2, q t) E v

/-- **Events of different places have the product of the weights**: the patterns of all places and
the sites are quasi-independent on the event `A` of weight `a`, and the places have different
sites. -/
theorem dom_local_sites [Fintype X] [Nonempty P] {A : Set Ω} {a : ℝ≥0∞} {on : τ → Set Ω}
    {q : τ → ℝ≥0∞} {pt : X → P → Set Ω} {W : X → P → ℝ≥0∞} {σ : X → Type*} (g : ∀ x, σ x → τ)
    (hg : ∀ x, Function.Injective (g x)) (hd : ∀ x y s t, g x s = g y t → x = y)
    (hbase : ∀ (s : X → P) (T : Finset τ), Dom B w (A ∩ ((⋂ x, pt x (s x)) ∩ Sites on T))
      (a * ((∏ x, W x (s x)) * ∏ t ∈ T, q t)))
    {E : X → Set Ω} {v : X → ℝ≥0∞}
    (hE : ∀ x, LocDom (pt x) (W x) (fun t => on (g x t)) (fun t => q (g x t)) (E x) (v x)) :
    Dom B w (A ∩ {ω | ∀ x, ω ∈ E x}) (a * ∏ x, v x) := by
  classical
  have h1 := Dom.comap (B := B) (w := w) id A a (fun p => ?_) (Dom.iInter hE)
  · exact h1.mono (fun ω hω => ⟨hω.1, Set.mem_iInter.mpr hω.2⟩) le_rfl
  have hdis : (↑(univ : Finset X) : Set X).PairwiseDisjoint
      fun x => (p x).2.map ⟨g x, hg x⟩ := by
    intro x _ y _ hxy
    rw [Function.onFun, disjoint_left]
    intro t ht ht'
    obtain ⟨s, -, rfl⟩ := mem_map.mp ht
    obtain ⟨s', -, h⟩ := mem_map.mp ht'
    exact hxy (hd _ _ _ _ h.symm)
  refine (hbase (fun x => (p x).1) (univ.biUnion fun x => (p x).2.map ⟨g x, hg x⟩)).mono
    (fun ω hω => ⟨hω.1, ?_, ?_⟩) (le_of_eq ?_)
  · exact Set.mem_iInter.mpr fun x => (Set.mem_iInter.mp hω.2 x).1
  · intro t ht
    obtain ⟨x, -, hx⟩ := mem_biUnion.mp ht
    obtain ⟨s, hs, rfl⟩ := mem_map.mp hx
    exact (Set.mem_iInter.mp hω.2 x).2 s hs
  · rw [prod_biUnion hdis, ← prod_mul_distrib]
    refine congrArg (a * ·) (prod_congr rfl fun x _ => ?_)
    rw [prod_map]
    rfl

variable {σ : Type*} {pt : P → Set Ω} {W : P → ℝ≥0∞} {on : σ → Set Ω} {q : σ → ℝ≥0∞}

/-- One of a set of sites is on. -/
theorem locDom_site {p₀ : P} (hp : pt p₀ = Set.univ) (hW : W p₀ = 1) (M : Finset σ) :
    LocDom pt W on q {ω | ∃ t ∈ M, ω ∈ on t} (∑ t ∈ M, q t) := by
  classical
  refine Dom.mono (Dom.biUnion M (E := fun t => {ω | ω ∈ on t}) fun t _ => ?_)
    (fun ω hω => by simpa using hω) le_rfl
  refine (Dom.base (p₀, {t})).mono (fun ω hω => ⟨hp ▸ Set.mem_univ ω, fun s hs => ?_⟩) ?_
  · rw [mem_singleton.mp hs]
    exact hω
  · simp [hW]

/-- No condition. -/
theorem locDom_univ {p₀ : P} (hp : pt p₀ = Set.univ) (hW : W p₀ = 1) :
    LocDom pt W on q Set.univ 1 :=
  (Dom.base (p₀, (∅ : Finset σ))).mono
    (fun ω _ => ⟨hp ▸ Set.mem_univ ω, fun s hs => absurd hs (notMem_empty s)⟩) (by simp [hW])

/-- A pattern. -/
theorem locDom_pat (p : P) : LocDom pt W on q (pt p) (W p) :=
  (Dom.base (p, (∅ : Finset σ))).mono
    (fun _ hω => ⟨hω, fun s hs => absurd hs (notMem_empty s)⟩) (by simp)

/-- **Every element of `K` is hit**, by an error `inh i` that was there before or by one of the
sites of `H i`. If the errors on a set `U` have at most the weight `g λ ^ |U|` and the sites of
every `H i` have weights with sum at most `h`, then the weight is `g (λ + h) ^ |K|`. -/
theorem locDom_hits {ι' : Type*} (K : Finset ι') {inh : ι' → Set Ω} {g lam h : ℝ≥0∞}
    (hP : ∀ U ⊆ K, {ω | ∀ i ∈ U, ω ∈ inh i} = ∅ ∨
      ∃ p, {ω | ∀ i ∈ U, ω ∈ inh i} ⊆ pt p ∧ W p ≤ g * lam ^ #U)
    (H : ι' → Finset σ) (hd : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → Disjoint (H i) (H j))
    (hH : ∀ i ∈ K, ∑ t ∈ H i, q t ≤ h) :
    LocDom pt W on q {ω | ∀ i ∈ K, ω ∈ inh i ∨ ∃ t ∈ H i, ω ∈ on t} (g * (lam + h) ^ #K) := by
  classical
  let Bi : ∀ i : K, Option (H i) → Set Ω := fun i o => o.elim (inh i) fun t => on t
  let wi : ∀ i : K, Option (H i) → ℝ≥0∞ := fun i o => o.elim lam fun t => q t
  have h1 : ∀ i : K, Dom (Bi i) (wi i) {ω | ω ∈ inh i ∨ ∃ t ∈ H i, ω ∈ on t} (lam + h) :=
    fun i => by
      refine ((Dom.base (B := Bi i) (w := wi i) none).union (Dom.iUnion fun t : H i =>
        Dom.base (B := Bi i) (w := wi i) (some t))).mono (fun ω hω => ?_) ?_
      · rcases hω with hω | ⟨t, ht, hω⟩
        · exact Or.inl hω
        · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨t, ht⟩, hω⟩)
      · refine add_le_add le_rfl (le_trans (le_of_eq ?_) (hH i i.property))
        exact sum_coe_sort (H i) q
  have h2 := Dom.comap (B := fun p : P × Finset σ => pt p.1 ∩ Sites on p.2)
    (w := fun p => W p.1 * ∏ t ∈ p.2, q t) id Set.univ g (fun o => ?_) (Dom.iInter h1)
  · refine h2.mono (fun ω hω => ⟨Set.mem_univ ω, Set.mem_iInter.mpr fun i => hω i i.property⟩) ?_
    rw [prod_const, card_univ, Fintype.card_coe]
  -- the elements hit before, and the sites that are on
  let U : Finset ι' := (univ.filter fun i : K => o i = none).map (Function.Embedding.subtype _)
  let T : Finset σ := univ.biUnion fun i : K => (o i).elim ∅ fun t => {(t : σ)}
  have hU : U ⊆ K := fun i hi => by
    obtain ⟨i, -, rfl⟩ := mem_map.mp hi
    exact i.property
  have hin : ∀ ω ∈ Set.univ ∩ id ⁻¹' ⋂ i, Bi i (o i), ω ∈ {ω | ∀ i ∈ U, ω ∈ inh i} :=
    fun ω hω i hi => by
      obtain ⟨i', hi', rfl⟩ := mem_map.mp hi
      have h3 := Set.mem_iInter.mp hω.2 i'
      have hn : o i' = none := (mem_filter.mp hi').2
      rw [hn] at h3
      exact h3
  rcases hP U hU with he | ⟨p, hp, hW⟩
  · refine Dom.empty.mono (fun ω hω => ?_) le_rfl
    rw [← he]
    exact hin ω hω
  · refine (Dom.base (p, T)).mono (fun ω hω => ⟨hp (hin ω hω), fun t ht => ?_⟩) ?_
    · obtain ⟨i, -, hi⟩ := mem_biUnion.mp ht
      have h3 := Set.mem_iInter.mp hω.2 i
      rcases ho : o i with _ | t'
      · rw [ho] at hi
        exact absurd hi (notMem_empty t)
      · rw [ho] at hi h3
        rw [mem_singleton.mp hi]
        exact h3
    · have hT : ∏ t ∈ T, q t = ∏ i : K, (o i).elim 1 fun t => q t := by
        rw [prod_biUnion]
        · refine prod_congr rfl fun i _ => ?_
          rcases o i with _ | t
          · exact prod_empty
          · exact prod_singleton _ _
        · intro i _ j _ hij
          have h4 := hd i i.property j j.property fun he => hij (Subtype.ext he)
          have key : ∀ (a : Option (H i)) (b : Option (H j)),
              Disjoint (a.elim (∅ : Finset σ) fun t => {(t : σ)})
                (b.elim (∅ : Finset σ) fun t => {(t : σ)}) := by
            rintro (_ | t) (_ | t')
            · exact disjoint_empty_left _
            · exact disjoint_empty_left _
            · exact disjoint_empty_right _
            · refine disjoint_singleton.mpr fun he => ?_
              exact disjoint_left.mp h4 t.property (he ▸ t'.property)
          exact key (o i) (o j)
      have hc : ∏ i : K, wi i (o i) = lam ^ #U * ∏ i : K, (o i).elim 1 fun t => q t := by
        have h5 : ∀ i : K, wi i (o i) = (if o i = none then lam else 1) *
            (o i).elim 1 fun t => q t := fun i => by
          rcases o i with _ | t <;> simp [wi]
        rw [prod_congr rfl fun i _ => h5 i, prod_mul_distrib, prod_ite, prod_const_one, mul_one,
          prod_const, card_map]
      rw [hc, ← mul_assoc]
      exact mul_le_mul' hW hT.le

end Local

/-! ### Errors and patterns of a block -/

section Leaf

variable {n : ℕ} {β g lam : ℝ≥0∞}

/-- **The errors of a block of `n` qubits** in the Z picture: a mark, and the flipped qubits. -/
abbrev LErr (n : ℕ) : Type := Bool × (Fin n → Bool)

/-- **A pattern**: the mark, or the flips of a set of qubits of a block without mark. -/
abbrev LPat (n : ℕ) : Type := Option (Finset (Fin n))

/-- The errors match the pattern. -/
def LPat.Match : LPat n → LErr n → Prop
  | none, e => e.1 = true
  | some s, e => ∀ i ∈ s, e.1 = false ∧ e.2 i = true

/-- **The weight of a pattern**: `β` for the mark, `g λ ^ |s|` for a set `s` that is not empty. -/
noncomputable def LPat.wt (β g lam : ℝ≥0∞) : LPat n → ℝ≥0∞
  | none => β
  | some s => if s = ∅ then 1 else g * lam ^ #s

theorem LPat.match_empty (e : LErr n) : LPat.Match (some ∅) e := fun _ hi =>
  absurd hi (notMem_empty _)

theorem LPat.wt_empty : LPat.wt β g lam (some ∅ : LPat n) = 1 := ite_eq_left rfl

theorem LPat.wt_mono {β' g' lam' : ℝ≥0∞} (hβ : β ≤ β') (hg : g ≤ g') (hl : lam ≤ lam')
    (s : LPat n) : s.wt β g lam ≤ s.wt β' g' lam' := by
  rcases s with _ | s
  · exact hβ
  · simp only [LPat.wt]
    split_ifs
    · exact le_rfl
    · gcongr

/-- A pattern that errors `0` match has weight one. -/
theorem LPat.wt_of_match_zero {s : LPat n} (h : s.Match 0) : s.wt β g lam = 1 := by
  rcases s with _ | s
  · exact absurd h Bool.false_ne_true
  · refine ite_eq_left (eq_empty_iff_forall_notMem.mpr fun i hi => ?_)
    exact Bool.false_ne_true (h i hi).2

/-- **A pattern absorbs a factor `γ ≥ 1`** into the mark and the constant of the block. -/
theorem LPat.wt_smul {γ : ℝ≥0∞} (s : LPat n) : s.wt (γ * β) (γ * g) lam = 1 ∨
    γ * s.wt β g lam = s.wt (γ * β) (γ * g) lam := by
  rcases s with _ | s
  · exact Or.inr rfl
  · by_cases h : s = ∅
    · exact Or.inl (ite_eq_left h)
    · right
      simp only [LPat.wt, h, ite_false, mul_assoc]

variable {Ω σ : Type*} {e : Ω → LErr n} {on : σ → Set Ω} {q : σ → ℝ≥0∞}

/-- **Every qubit of `K` of a block without mark is flipped**, before or by a new fault. -/
theorem locDom_flips (hg : 1 ≤ g) (K : Finset (Fin n)) {h : ℝ≥0∞} (H : Fin n → Finset σ)
    (hd : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → Disjoint (H i) (H j)) (hH : ∀ i ∈ K, ∑ t ∈ H i, q t ≤ h) :
    LocDom (fun p : LPat n => {ω | p.Match (e ω)}) (LPat.wt β g lam) on q
      {ω | ∀ i ∈ K, ((e ω).1 = false ∧ (e ω).2 i = true) ∨ ∃ t ∈ H i, ω ∈ on t}
      (g * (lam + h) ^ #K) := by
  refine locDom_hits K (inh := fun i => {ω | (e ω).1 = false ∧ (e ω).2 i = true})
    (fun U _ => Or.inr ⟨some U, fun ω hω => hω, ?_⟩) H hd hH
  simp only [LPat.wt]
  split_ifs with hU
  · rw [hU, card_empty, pow_zero, mul_one]
    exact hg
  · exact le_rfl

/-- **Enough elements are hit by sites**: `m` of the elements of a finite type, each with sites
whose weights have a sum at most `h`. -/
theorem locDom_card {P ι' : Type*} [Fintype ι'] {pt : P → Set Ω} {W : P → ℝ≥0∞} {p₀ : P}
    (hp : pt p₀ = Set.univ) (hW : W p₀ = 1) (m : ℕ) {h : ℝ≥0∞} (H : ι' → Finset σ)
    (hd : ∀ i j, i ≠ j → Disjoint (H i) (H j)) (hH : ∀ i, ∑ t ∈ H i, q t ≤ h) {v : Ω → ι' → Prop}
    [∀ ω, DecidablePred (v ω)] (hv : ∀ ω i, v ω i → ∃ t ∈ H i, ω ∈ on t) :
    LocDom pt W on q {ω | m ≤ #{i | v ω i}} ((Fintype.card ι').choose m * h ^ m) := by
  classical
  refine Dom.mono (Dom.biUnion (powersetCard m (univ : Finset ι')) (v := fun _ => h ^ m)
    (E := fun K => {ω | ∀ i ∈ K, ω ∈ (∅ : Set Ω) ∨ ∃ t ∈ H i, ω ∈ on t}) fun K hK => ?_)
    (fun ω hω => ?_) (le_of_eq ?_)
  · have := locDom_hits (pt := pt) (W := W) (on := on) (q := q) K (inh := fun _ => ∅) (g := 1)
      (lam := 0) (fun U _ => ?_) H (fun i _ j _ => hd i j) fun i _ => hH i
    · rwa [(mem_powersetCard.mp hK).2, zero_add, one_mul] at this
    · rcases U.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
      · exact Or.inr ⟨p₀, fun ω _ => hp ▸ Set.mem_univ ω, by simp [hW]⟩
      · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun ω hω => hω i hi)
  · obtain ⟨K, hK, hc⟩ := exists_subset_card_eq (Set.mem_ofPred_eq ▸ hω)
    refine Set.mem_iUnion₂.mpr ⟨K, mem_powersetCard.mpr ⟨subset_univ K, hc⟩, fun i hi => ?_⟩
    exact Or.inr (hv ω i (mem_filter.mp (hK hi)).2)
  · rw [sum_const, card_powersetCard, card_univ, nsmul_eq_mul]

end Leaf

end BiasedDirect
