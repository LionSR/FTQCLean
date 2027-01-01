/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Fibonacci.Stage

/-!
# Domination for faults of several kinds

Biased noise has two kinds of faults with different rates, and which fault is of which kind depends
on the location. The domination of events of fault assignments by the events "all locations of `S`
are faulty" (`WeightedCover.Cov`) is used here for faults of several kinds: the basic events are
"the location `l` has a fault of the kind `k`, for all `(l, k)` in `S`", with the product of the
rates of the kinds (`WeightedCover.CovK`). The rules are those of one kind: events of disjoint
regions have the product of the weights, and the first accepted attempt has the weight of one
attempt times the sum of the powers of the probability of rejection.

## Main definitions

* `WeightedCover.CovK`: domination of an event of fault assignments, for several kinds of faults.

## Main statements

* `WeightedCover.Dom.iInter_sites`: events of families of sites with disjoint images.
* `WeightedCover.cov_iff_covK`: the case of one kind.
* `FibonacciScheme.covK_first`, `FibonacciScheme.covK_exhaust`: the first accepted attempt.

Source: P. Aliferis and J. Preskill, *Fault-tolerant quantum computation against biased noise*,
arXiv:0710.1301, Section II; D. Gottesman, *Surviving as a Quantum Computer in a Classical World*
(draft of 31 March 2026), Section 15.5.
-/

open Finset
open scoped ENNReal

namespace WeightedCover

/-! ### Families of sites -/

/-- **Independent families of sites**: the sites of the families `i` are different sites of one
family, and an event of each family is given. -/
theorem Dom.iInter_sites {Ω σ ι : Type*} [Fintype ι] {Ω' σ' : ι → Type*} {on : σ → Set Ω}
    {q : σ → ℝ≥0∞} {on' : ∀ i, σ' i → Set (Ω' i)} {q' : ∀ i, σ' i → ℝ≥0∞} (f : ∀ i, Ω → Ω' i)
    (g : ∀ i, σ' i → σ) (hg : ∀ i, Function.Injective (g i))
    (hd : ∀ i j a b, g i a = g j b → i = j) (hon : ∀ i s x, f i x ∈ on' i s → x ∈ on (g i s))
    (hq : ∀ i s, q (g i s) = q' i s) {E : ∀ i, Set (Ω' i)} {v : ι → ℝ≥0∞}
    (h : ∀ i, Dom (Sites (on' i)) (fun S => ∏ s ∈ S, q' i s) (E i) (v i)) :
    Dom (Sites on) (fun S => ∏ s ∈ S, q s) {x | ∀ i, f i x ∈ E i} (∏ i, v i) := by
  classical
  have h1 := fun i => Dom.comap' (B := fun S : Finset (σ' i) => {x | f i x ∈ Sites (on' i) S})
    (w := fun S => ∏ s ∈ S, q' i s) (f i) (fun S => Dom.base (B := fun S : Finset (σ' i) =>
      {x | f i x ∈ Sites (on' i) S}) S) (h i)
  refine Dom.mono (Dom.trans (fun S => ?_) (Dom.iInter h1)) (fun x hx => by simpa using hx) le_rfl
  have hdis : (↑(univ : Finset ι) : Set ι).PairwiseDisjoint fun i => (S i).map ⟨g i, hg i⟩ := by
    intro i _ j _ hij
    rw [Function.onFun, disjoint_left]
    intro x hx hy
    simp only [mem_map, Function.Embedding.coeFn_mk] at hx hy
    obtain ⟨a, -, rfl⟩ := hx
    obtain ⟨b, -, hb⟩ := hy
    exact hij (hd _ _ _ _ hb.symm)
  refine (Dom.base (univ.biUnion fun i => (S i).map ⟨g i, hg i⟩)).mono (fun x hx => ?_) ?_
  · simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hx
    simp only [Sites, mem_biUnion, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk,
      Set.mem_ofPred_eq]
    rintro _ ⟨i, a, ha, rfl⟩
    exact hon i a x (hx i a ha)
  · rw [prod_biUnion hdis]
    refine le_of_eq (prod_congr rfl fun i _ => ?_)
    rw [prod_map]
    exact prod_congr rfl fun s _ => hq i s

/-! ### Kinds of faults -/

section Kinds

variable {L V K : Type*} {B : L → K → Set V} {q : K → ℝ≥0∞} {E E' : Set (L → V)} {v v' : ℝ≥0∞}

/-- **Domination of an event of fault assignments** by the events "the location `l` has a fault of
the kind `k` for all `(l, k)` in `S`", with the product of the rates `q k`; the faults of the kind
`k` at the location `l` are those of `B l k`. -/
def CovK (B : L → K → Set V) (q : K → ℝ≥0∞) (E : Set (L → V)) (v : ℝ≥0∞) : Prop :=
  Dom (Sites fun s : L × K => {F : L → V | F s.1 ∈ B s.1 s.2}) (fun S => ∏ s ∈ S, q s.2) E v

theorem CovK.mono (h : CovK B q E v) (hE : E' ⊆ E) (hv : v ≤ v') : CovK B q E' v' :=
  Dom.mono h hE hv

theorem CovK.one : CovK B q E 1 := by
  have := Dom.base (B := Sites fun s : L × K => {F : L → V | F s.1 ∈ B s.1 s.2})
    (w := fun S => ∏ s ∈ S, q s.2) ∅
  exact this.mono (fun _ _ s hs => absurd hs (notMem_empty s)) (by simp)

theorem CovK.empty : CovK B q (∅ : Set (L → V)) v := Dom.empty

/-- One kind of faults is the domination of `WeightedCover.Cov`. -/
theorem cov_iff_covK [Zero V] {q : ℝ≥0∞} :
    Cov q E v ↔ CovK (fun _ (_ : Unit) => {x : V | x ≠ 0}) (fun _ => q) E v := by
  classical
  constructor
  · intro h
    refine Dom.trans (fun S => ?_) h
    refine (Dom.base (S.map ⟨fun l => (l, ()), fun a b hab => (Prod.ext_iff.mp hab).1⟩)).mono
      (fun F hF s hs => ?_) (by simp)
    obtain ⟨l, hl, rfl⟩ := mem_map.mp hs
    exact hF l hl
  · intro h
    refine Dom.trans (fun S => ?_) h
    refine (Dom.base (S.image Prod.fst)).mono (fun F hF s hs => ?_) (le_of_eq ?_)
    · obtain ⟨l, hl, rfl⟩ := mem_image.mp hs
      exact hF l hl
    · rw [card_image_of_injective _ fun a b hab => Prod.ext hab rfl, prod_const]

/-- **Events of disjoint regions**: the regions are the images of the injections `g i`. -/
theorem CovK.iInter_regions {ι : Type*} [Fintype ι] {R : ι → Type*} (g : ∀ i, R i → L)
    (hg : ∀ i, Function.Injective (g i)) (hd : ∀ i j a b, g i a = g j b → i = j)
    {E : ∀ i, Set (R i → V)} {v : ι → ℝ≥0∞} (h : ∀ i, CovK (fun a => B (g i a)) q (E i) (v i)) :
    CovK B q {F : L → V | ∀ i, F ∘ g i ∈ E i} (∏ i, v i) :=
  Dom.iInter_sites (Ω' := fun i => R i → V) (σ' := fun i => R i × K)
    (on' := fun i s => {F : R i → V | F s.1 ∈ B (g i s.1) s.2}) (q' := fun _ s => q s.2)
    (fun i F => F ∘ g i) (fun i s => (g i s.1, s.2)) (fun i _ _ hab =>
      Prod.ext (hg i (Prod.ext_iff.mp hab).1) (Prod.ext_iff.mp hab).2)
    (fun i j _ _ hab => hd i j _ _ (Prod.ext_iff.mp hab).1) (fun _ _ _ hx => hx)
    (fun _ _ => rfl) h

/-- Events of two disjoint regions have the product of the weights. -/
theorem CovK.inter_sum {A A' : Type*} {B : A ⊕ A' → K → Set V} {E : Set (A → V)}
    {E' : Set (A' → V)} (h : CovK (fun a => B (Sum.inl a)) q E v)
    (h' : CovK (fun a => B (Sum.inr a)) q E' v') :
    CovK B q {F : A ⊕ A' → V | (fun a => F (Sum.inl a)) ∈ E ∧ (fun a => F (Sum.inr a)) ∈ E'}
      (v * v') := by
  classical
  have h1 := Dom.comap' (B := fun S : Finset (A × K) => {F : A ⊕ A' → V | (fun a => F (Sum.inl a)) ∈
    Sites (fun s : A × K => {F : A → V | F s.1 ∈ B (Sum.inl s.1) s.2}) S})
    (w := fun S => ∏ s ∈ S, q s.2) (fun F : A ⊕ A' → V => fun a => F (Sum.inl a))
      (fun S => Dom.base (B := fun S : Finset (A × K) => {F : A ⊕ A' → V |
        (fun a => F (Sum.inl a)) ∈ Sites (fun s : A × K => {F : A → V |
          F s.1 ∈ B (Sum.inl s.1) s.2}) S}) S) h
  have h2 := Dom.comap' (B := fun S : Finset (A' × K) => {F : A ⊕ A' → V |
    (fun a => F (Sum.inr a)) ∈
      Sites (fun s : A' × K => {F : A' → V | F s.1 ∈ B (Sum.inr s.1) s.2}) S})
    (w := fun S => ∏ s ∈ S, q s.2) (fun F : A ⊕ A' → V => fun a => F (Sum.inr a))
      (fun S => Dom.base (B := fun S : Finset (A' × K) => {F : A ⊕ A' → V |
        (fun a => F (Sum.inr a)) ∈ Sites (fun s : A' × K => {F : A' → V |
          F s.1 ∈ B (Sum.inr s.1) s.2}) S}) S) h'
  refine Dom.mono (Dom.trans (fun S => ?_) (Dom.inter h1 h2)) (fun F hF => hF) le_rfl
  let e1 : A × K ↪ (A ⊕ A') × K := ⟨fun s => (Sum.inl s.1, s.2), fun a b hab => by
    simpa [Prod.ext_iff] using hab⟩
  let e2 : A' × K ↪ (A ⊕ A') × K := ⟨fun s => (Sum.inr s.1, s.2), fun a b hab => by
    simpa [Prod.ext_iff] using hab⟩
  have hdis : Disjoint (S.1.map e1) (S.2.map e2) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨a, -, rfl⟩ := mem_map.mp hx
    obtain ⟨b, -, hb⟩ := mem_map.mp hy
    exact absurd (congrArg Prod.fst hb) (by simp [e1, e2])
  refine (Dom.base (S.1.map e1 ∪ S.2.map e2)).mono (fun F hF s hs => ?_) (le_of_eq ?_)
  · rcases mem_union.mp hs with hs | hs
    · obtain ⟨a, ha, rfl⟩ := mem_map.mp hs
      exact hF.1 a ha
    · obtain ⟨a, ha, rfl⟩ := mem_map.mp hs
      exact hF.2 a ha
  · rw [prod_union hdis, prod_map, prod_map]
    rfl

/-- An event of the faults of a region. -/
theorem CovK.region {R : Type*} {g : R → L} (hg : Function.Injective g) {E : Set (R → V)}
    (h : CovK (fun a => B (g a)) q E v) : CovK B q {F : L → V | F ∘ g ∈ E} v := by
  have := CovK.iInter_regions (B := B) (ι := Unit) (fun _ => g) (fun _ => hg)
    (fun _ _ _ _ _ => rfl) (E := fun _ => E) (v := fun _ => v) fun _ => h
  exact this.mono (fun F hF _ => hF) (by simp)

end Kinds

end WeightedCover

namespace FibonacciScheme

open WeightedCover CSSTower

/-! ### The first accepted attempt -/

section First

variable {R V K : Type} {M : ℕ} {B : R → K → Set V} {q : K → ℝ≥0∞} {ρ γ v : ℝ≥0∞}
  {acc : (R → V) → Bool} {E : Set (R → V)}

/-- **An event of the chosen attempt, accepted**, for several kinds of faults. -/
theorem covK_first (hE : CovK B q {F : R → V | acc F = true ∧ F ∈ E} v)
    (hρ : CovK B q {F : R → V | acc F = false} ρ) (hγ : ∑ k ∈ range (M + 1), ρ ^ k ≤ γ) :
    CovK (fun l : Fin (M + 1) × R => B l.2) q
      {F : Fin (M + 1) × R → V | acc (got acc F) = true ∧ got acc F ∈ E} (γ * v) := by
  have h1 : ∀ k : Fin (M + 1), CovK (fun l : Fin (M + 1) × R => B l.2) q
      {F : Fin (M + 1) × R → V | (∀ k' < k, acc (fun l => F (k', l)) = false) ∧
        acc (fun l => F (k, l)) = true ∧ (fun l => F (k, l)) ∈ E} (ρ ^ (k : ℕ) * v) := by
    intro k
    have := CovK.iInter_regions (B := fun l : Fin (M + 1) × R => B l.2) (q := q)
      (ι := Fin (M + 1)) (R := fun _ => R)
      (fun k l => (k, l)) (fun k => Prod.mk_right_injective k)
      (fun _ _ _ _ h => (Prod.ext_iff.mp h).1)
      (E := fun k' => if k' < k then {F | acc F = false} else
        if k' = k then {F | acc F = true ∧ F ∈ E} else Set.univ)
      (v := fun k' => if k' < k then ρ else if k' = k then v else 1) fun k' => by
        by_cases h : k' < k
        · simpa only [h, ite_true] using hρ
        · by_cases h' : k' = k
          · subst h'
            simpa only [lt_irrefl, ite_false, ite_true] using hE
          · simpa only [h, h', ite_false] using CovK.one
    refine this.mono (fun F hF k' => ?_) (le_of_eq ?_)
    · by_cases h : k' < k
      · simp only [h, ite_true]
        exact hF.1 k' h
      · by_cases h' : k' = k
        · subst h'
          simp only [lt_irrefl, ite_false, ite_true]
          exact hF.2
        · simp only [h, h', ite_false]
          exact Set.mem_univ _
    · have h2 : ∀ k' : Fin (M + 1), (if k' < k then ρ else if k' = k then v else 1) =
          (if k' < k then ρ else 1) * if k' = k then v else 1 := fun k' => by
        by_cases h : k' < k
        · simp [h, h.ne]
        · simp [h]
      rw [prod_congr rfl fun k' _ => h2 k', prod_mul_distrib, prod_ite_eq' univ k,
        ite_eq_left (mem_univ k), prod_ite, prod_const_one, mul_one, prod_const]
      congr 2
      rw [← Fin.card_Iio k]
      congr 1
      ext k'
      simp
  refine (Dom.iUnion h1).mono (fun F hF => ?_) ?_
  · have h2 : ∃ k, acc (fun l => F (k, l)) = true := ⟨_, hF.1⟩
    obtain ⟨h3, h4⟩ := firstOk_spec (fun k => acc fun l => F (k, l)) h2
    exact Set.mem_iUnion.mpr ⟨_, h4, h3, hF.2⟩
  · rw [← sum_mul, Fin.sum_univ_eq_sum_range fun k => ρ ^ k]
    exact mul_le_mul_left hγ v

/-- **No attempt is accepted**, for several kinds of faults. -/
theorem covK_exhaust (hρ : CovK B q {F : R → V | acc F = false} ρ) :
    CovK (fun l : Fin (M + 1) × R => B l.2) q
      {F : Fin (M + 1) × R → V | acc (got acc F) = false} (ρ ^ (M + 1)) := by
  have := CovK.iInter_regions (B := fun l : Fin (M + 1) × R => B l.2) (q := q)
    (ι := Fin (M + 1)) (R := fun _ => R) (fun k l => (k, l)) (fun k => Prod.mk_right_injective k)
    (fun _ _ _ _ h => (Prod.ext_iff.mp h).1) (E := fun _ => {F | acc F = false})
    (v := fun _ => ρ) fun _ => hρ
  refine this.mono (fun F hF k => ?_) (by simp)
  by_contra hk
  have h2 : ∃ k, acc (fun l => F (k, l)) = true := ⟨k, Bool.not_eq_false _ ▸ hk⟩
  have h3 := (firstOk_spec (fun k => acc fun l => F (k, l)) h2).1
  have h4 : acc (got acc F) = false := hF
  exact Bool.false_ne_true (h4.symm.trans h3)

end First

/-! ### Parts with several attempts -/

section Parts

variable {ι : Type} [Fintype ι] {R : ι → Type} {K C : Type} {M : ℕ}
  {B : ∀ i, R i → K → Set Fault} {B' : C → K → Set Fault} {q : K → ℝ≥0∞} {ρ v : ι → ℝ≥0∞}
  {acc : ∀ i, (R i → Fault) → Bool} {E : ∀ i, Set (R i → Fault)}

/-- The kinds of the faults of a stage: those of its parts and of its own locations. -/
def stageK (B : ∀ i, R i → K → Set Fault) (B' : C → K → Set Fault) :
    (Σ i, Fin (M + 1) × R i) ⊕ C → K → Set Fault :=
  Sum.elim (fun x => B x.1 x.2.2) B'

/-- **Events of the chosen attempts of all parts** and of the own locations of a stage. -/
theorem covK_parts (h : ∀ i, CovK (fun l : Fin (M + 1) × R i => B i l.2) q
    {F | acc i (got (acc i) F) = true ∧ got (acc i) F ∈ E i} (v i)) {E' : Set (C → Fault)}
    {v' : ℝ≥0∞} (hE : CovK B' q E' v') :
    CovK (stageK (M := M) B B') q {F : (Σ i, Fin (M + 1) × R i) ⊕ C → Fault |
      (∀ i, acc i (partGot acc F F i) = true ∧ partGot acc F F i ∈ E i) ∧
        (fun l => F (Sum.inr l)) ∈ E'} ((∏ i, v i) * v') := by
  have hd : ∀ (i i' : ι) (a : Fin (M + 1) × R i) (b : Fin (M + 1) × R i'),
      (⟨i, a⟩ : Σ i, Fin (M + 1) × R i) = ⟨i', b⟩ → i = i' := fun _ _ _ _ h => congrArg Sigma.fst h
  have h1 := CovK.iInter_regions (V := Fault) (q := q) (L := Σ i, Fin (M + 1) × R i)
    (B := fun x => B x.1 x.2.2) (R := fun i => Fin (M + 1) × R i)
    (fun i a => ⟨i, a⟩) (fun i => sigma_mk_injective (β := fun i => Fin (M + 1) × R i))
    hd h
  exact (CovK.inter_sum (B := stageK (M := M) B B') h1 hE).mono (fun F hF => hF) le_rfl

omit [Fintype ι] in
/-- **A part has no accepted attempt.** -/
theorem covK_part_exhaust (h : ∀ i, CovK (B i) q {F | acc i F = false} (ρ i)) (i : ι) :
    CovK (stageK (M := M) B B') q {F : (Σ i, Fin (M + 1) × R i) ⊕ C → Fault |
      acc i (partGot acc F F i) = false} (ρ i ^ (M + 1)) := by
  have hg : Function.Injective fun l : Fin (M + 1) × R i =>
      (Sum.inl ⟨i, l⟩ : (Σ i, Fin (M + 1) × R i) ⊕ C) :=
    Sum.inl_injective.comp (sigma_mk_injective (β := fun i => Fin (M + 1) × R i))
  exact (CovK.region (B := stageK (M := M) B B') hg
    (covK_exhaust (M := M) (h i))).mono (fun F hF => hF) le_rfl

/-- **Some part has no accepted attempt.** -/
theorem covK_parts_exhaust (h : ∀ i, CovK (B i) q {F | acc i F = false} (ρ i)) :
    CovK (stageK (M := M) B B') q {F : (Σ i, Fin (M + 1) × R i) ⊕ C → Fault |
      ∃ i, acc i (partGot acc F F i) = false} (∑ i, ρ i ^ (M + 1)) :=
  Dom.mono (Dom.iUnion fun i => covK_part_exhaust h i) (fun _ hF => Set.mem_iUnion.mpr hF) le_rfl

end Parts

end FibonacciScheme
