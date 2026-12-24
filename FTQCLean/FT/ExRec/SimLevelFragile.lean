/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.SimLevel
import FTQCLean.FT.Threshold.ThresholdSurface

/-!
# One level of a tower with fragile gadget locations, for any noise

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 13.5 (magic states
are produced with errors by a gadget that is not fault tolerant, then distilled) with
Section 14.3 (Procedure 14.1, Lemma 14.5, Theorem 14.6) and Theorem 10.4.

A level of concatenation in which some gadgets have **fragile** locations: one fault at a
fragile location makes the simulated location bad (the encoder of a magic-state injection),
while every other location is bad only when its extended rectangle has `t + 1` faults
(Procedure 14.1). The malignant sets of a location are the sets of `t + 1` non-fragile
locations of its extended rectangle and the singletons of its fragile locations, so the rate
of an ordinary location is squared (`t = 1`) and the rate of an injection grows by a multiple
of the rate of the level below. Along a tower the injections keep a rate linear in the
physical rate, the ordinary locations a doubly exponentially small one.

Two rules have these malignant sets: `FragRule.union` runs Procedure 14.1 for the number of faults
and adds the locations with a faulty fragile location; `FragRule.criterion` runs Procedure 14.1
once, with the criterion `fragCount`. They differ in the truncation: in the second rule a location
that is bad through its fragile locations truncates the exRecs before it. The level is the same for
both, and for any noisy circuits.

## Main definitions

* `HilbertMB.FragRule`, `HilbertMB.FragRule.union`, `HilbertMB.FragRule.criterion`.
* `HilbertMB.FragLevel`: one level with fragile gadget locations; `HilbertMB.FragLevel.toSimLevel`:
  it is a level of a tower of simulations; `HilbertMB.FragLevel.toCount`: without fragile locations.
* `HilbertMB.fragStep`: the map of the two rates.

## Main statements

* `HilbertMB.FragLevel.rate_le`, `HilbertMB.FragLevel.profileReduces`: the rates of the simulated
  locations, by kind.
* `HilbertMB.iterate_fragStep_false`, `HilbertMB.iterate_fragStep_true_le`: the iterates of the two
  rates.
* `HilbertMB.FragLevel.exists_advNoise_zero`: `l` levels of a tower.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 13.5, 14.3, Definition 14.4, Procedure 14.1, Theorems 10.4, 14.6, 14.7.
-/

open Finset

namespace HilbertMB

/-! ### The map of the two rates -/

/-- **The rates after one level**, from the rates `r false` of the ordinary locations and
`r true` of the injections of the level below: an ordinary location has the rate
`C (r false) ^ (t + 1)`, an injection `r true + N r false + C (r false) ^ (t + 1)` (its `N`
fragile ordinary locations and its fragile injection count once). -/
def fragStep (C N : ℝ) (t : ℕ) (r : Bool → ℝ) : Bool → ℝ
  | false => C * r false ^ (t + 1)
  | true => r true + N * r false + C * r false ^ (t + 1)

/-- The map of the two rates preserves nonnegative rates. -/
theorem mapsTo_fragStep {C N : ℝ} (hC : 0 ≤ C) (hN : 0 ≤ N) (t : ℕ) :
    Set.MapsTo (fragStep C N t) {x | 0 ≤ x} {x | 0 ≤ x} := by
  intro x hx b
  have h0 : 0 ≤ x false := hx false
  have h1 : 0 ≤ x true := hx true
  cases b
  · exact mul_nonneg hC (pow_nonneg h0 _)
  · exact add_nonneg (add_nonneg h1 (mul_nonneg hN h0)) (mul_nonneg hC (pow_nonneg h0 _))

/-- **The ordinary rate after `l` levels** (`t = 1`): `(C x) ^ (2 ^ l) / C`. -/
theorem iterate_fragStep_false {C N : ℝ} (hC : C ≠ 0) (x : Bool → ℝ) (l : ℕ) :
    (fragStep C N 1)^[l] x false = 1 / C * (C * x false) ^ 2 ^ l := by
  induction l generalizing x with
  | zero => field_simp; simp [mul_comm]
  | succ l ih =>
    rw [Function.iterate_succ_apply, ih, pow_succ, pow_mul]
    simp only [fragStep]
    ring

/-- **One step of the two rates** (`t = 1`): when `C y false ≤ 1 / 2`, the ordinary rate stays
nonnegative and below `1 / (2 C)`, and `y true + 2 (N + 1) y false` does not increase. -/
theorem fragStep_one_step {C N : ℝ} (hC : 0 < C) (hN : 0 ≤ N) {y : Bool → ℝ}
    (hy : 0 ≤ y false) (hy2 : C * y false ≤ 1 / 2) :
    0 ≤ fragStep C N 1 y false ∧ C * fragStep C N 1 y false ≤ 1 / 2 ∧
      fragStep C N 1 y true + 2 * (N + 1) * fragStep C N 1 y false ≤
        y true + 2 * (N + 1) * y false := by
  simp only [fragStep]
  have h1 : 0 ≤ C * y false := mul_nonneg hC.le hy
  refine ⟨by positivity, by nlinarith, ?_⟩
  have h2 : C * y false ^ (1 + 1) ≤ y false / 2 := by nlinarith
  have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 2 * N + 3)
  linear_combination h3 + (1 / 2 : ℝ) * hy

/-- **The injection rate stays linear** (`t = 1`): when `C x false ≤ 1 / 2`, after any number
of levels the rate of an injection is at most `x true + 2 (N + 1) x false`. -/
theorem iterate_fragStep_true_le {C N : ℝ} (hC : 0 < C) (hN : 0 ≤ N) {x : Bool → ℝ}
    (hx : 0 ≤ x) (hx2 : C * x false ≤ 1 / 2) (l : ℕ) :
    (fragStep C N 1)^[l] x true ≤ x true + 2 * (N + 1) * x false := by
  have key : ∀ l, 0 ≤ (fragStep C N 1)^[l] x false ∧ C * (fragStep C N 1)^[l] x false ≤ 1 / 2 ∧
      (fragStep C N 1)^[l] x true + 2 * (N + 1) * (fragStep C N 1)^[l] x false ≤
        x true + 2 * (N + 1) * x false := by
    intro l
    induction l with
    | zero => exact ⟨hx false, hx2, le_rfl⟩
    | succ l ih =>
      obtain ⟨h0, h2, h3⟩ := ih
      obtain ⟨k0, k2, k3⟩ := fragStep_one_step (N := N) hC hN h0 h2
      rw [Function.iterate_succ_apply']
      exact ⟨k0, k2, k3.trans h3⟩
  obtain ⟨h0, -, h3⟩ := key l
  nlinarith

/-! ### Malignant sets with fragile locations

The malignant sets of a location are a family of sets of a fixed number of non-fragile faults and
the singletons of its fragile locations. -/

section Fragile

variable {J L : Type*} [DecidableEq L]

/-- **The weight of the malignant sets** (Theorem 14.6): at most `c` sets of `s` locations of rate
at most `q`, and the singletons of `X`, weigh at most `c q ^ s` plus the rates of `X`. -/
theorem sum_prod_union_singletons_le {P : Finset (Finset L)} {X : Finset L} {c s : ℕ}
    {p : L → ℝ} {q : ℝ} (hc : #P ≤ c) (hp0 : ∀ x, 0 ≤ p x) (hq0 : 0 ≤ q)
    (hP : ∀ S ∈ P, #S = s ∧ ∀ x ∈ S, p x ≤ q) :
    ∑ S ∈ P ∪ X.image (fun x => {x}), ∏ x ∈ S, p x ≤ c * q ^ s + ∑ x ∈ X, p x := by
  set Q := X.image fun x => ({x} : Finset L)
  have hsplit : ∑ S ∈ P ∪ Q, ∏ x ∈ S, p x ≤ (∑ S ∈ P, ∏ x ∈ S, p x) + ∑ S ∈ Q, ∏ x ∈ S, p x := by
    have h := sum_union_inter (s₁ := P) (s₂ := Q) (f := fun S => ∏ x ∈ S, p x)
    have h0 : 0 ≤ ∑ S ∈ P ∩ Q, ∏ x ∈ S, p x :=
      sum_nonneg fun S _ => prod_nonneg fun x _ => hp0 x
    linarith
  have hP' : ∑ S ∈ P, ∏ x ∈ S, p x ≤ c * q ^ s := by
    calc ∑ S ∈ P, ∏ x ∈ S, p x ≤ ∑ _S ∈ P, q ^ s := by
          refine sum_le_sum fun S hS => ?_
          rw [← (hP S hS).1, ← prod_const]
          exact prod_le_prod₀ (fun x _ => hp0 x) (hP S hS).2
      _ = #P * q ^ s := by rw [sum_const, nsmul_eq_mul]
      _ ≤ c * q ^ s := by gcongr
  have hQ : ∑ S ∈ Q, ∏ x ∈ S, p x = ∑ x ∈ X, p x := by
    rw [sum_image fun x _ y _ h => singleton_injective h]
    simp only [prod_singleton]
  linarith

omit [DecidableEq L] in
/-- **The two rates of a location with the fragile locations `X`** (Theorem 14.6 with two kinds of
location): when `X` is empty for an ordinary location and has at most one fragile and `N` ordinary
locations of the level above, the rates are at most those of `fragStep`. -/
theorem add_sum_le_fragStep {X : Finset L} {kind : L → Bool} {b : Bool} {N : ℕ} {r : Bool → ℝ}
    (hr : 0 ≤ r) (C : ℝ) (t : ℕ) (hb : b = false → X = ∅)
    (hone : #(X.filter fun x => kind x = true) ≤ 1)
    (hN : #(X.filter fun x => kind x = false) ≤ N) :
    C * r false ^ (t + 1) + ∑ x ∈ X, r (kind x) ≤ fragStep C N t r b := by
  cases b
  · simp [hb rfl, fragStep]
  · rw [← sum_filter_add_sum_filter_not X fun x => kind x = true]
    have h1 : ∑ x ∈ X.filter (fun x => kind x = true), r (kind x) ≤ r true := by
      calc _ = ∑ _x ∈ X.filter (fun x => kind x = true), r true :=
            sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2]
        _ = #(X.filter fun x => kind x = true) * r true := by rw [sum_const, nsmul_eq_mul]
        _ ≤ 1 * r true := by gcongr; exacts [hr true, by exact_mod_cast hone]
        _ = r true := one_mul _
    have h2 : ∑ x ∈ X.filter (fun x => ¬ kind x = true), r (kind x) ≤ N * r false := by
      calc _ = ∑ _x ∈ X.filter (fun x => ¬ kind x = true), r false :=
            sum_congr rfl fun x hx => by rw [Bool.eq_false_iff.2 (mem_filter.1 hx).2]
        _ = #(X.filter fun x => ¬ kind x = true) * r false := by rw [sum_const, nsmul_eq_mul]
        _ ≤ N * r false := by
            gcongr
            · exact hr false
            · simpa using hN
    simp only [fragStep]
    linarith

/-- **Disjoint witnesses with fragile locations** (Procedure 14.1): let every location `j ∈ T`
have a witness `S j` in the fault path `F` and in its exRec `ex j`, the witnesses being pairwise
disjoint, and let the fragile locations `fr j` of `j` lie in the exRec of `j` and in no other one.
Then the locations of `T` and those with a faulty fragile location have pairwise disjoint
witnesses in `F`: a fragile location, or the set `S j` without fragile locations. -/
theorem exists_disjoint_fragile_witness {T : Finset J} {F : Finset L} {ex fr S : J → Finset L}
    (hfr : ∀ j, fr j ⊆ ex j) (hex : ∀ {j j' x}, x ∈ fr j → x ∈ ex j' → j' = j)
    (hS : ∀ j ∈ T, S j ⊆ ex j ∧ S j ⊆ F)
    (hd : ∀ j ∈ T, ∀ j' ∈ T, j ≠ j' → Disjoint (S j) (S j')) :
    ∃ g : J → Finset L, (∀ j, (j ∈ T ∨ ∃ x ∈ F, x ∈ fr j) →
        ((∃ x ∈ fr j, {x} = g j) ∨ j ∈ T ∧ g j = S j ∧ g j ⊆ ex j \ fr j) ∧ g j ⊆ F) ∧
      ∀ j j', (j ∈ T ∨ ∃ x ∈ F, x ∈ fr j) → (j' ∈ T ∨ ∃ x ∈ F, x ∈ fr j') → j ≠ j' →
        Disjoint (g j) (g j') := by
  let g : J → Finset L := fun j => if h : ∃ x ∈ F, x ∈ fr j then {h.choose} else S j
  have hg : ∀ j, (j ∈ T ∨ ∃ x ∈ F, x ∈ fr j) →
      ((∃ x ∈ fr j, {x} = g j) ∨ j ∈ T ∧ g j = S j ∧ g j ⊆ ex j \ fr j) ∧ g j ⊆ F := by
    intro j hj
    by_cases h : ∃ x ∈ F, x ∈ fr j
    · simp only [g, dite_eq_left h, singleton_subset_iff]
      exact ⟨Or.inl ⟨_, h.choose_spec.2, rfl⟩, h.choose_spec.1⟩
    · have hT := hj.resolve_right h
      simp only [g, dite_eq_right h]
      exact ⟨Or.inr ⟨hT, trivial, fun x hx => mem_sdiff.2 ⟨(hS j hT).1 hx,
        fun hf => h ⟨x, (hS j hT).2 hx, hf⟩⟩⟩, (hS j hT).2⟩
  have hsub : ∀ j, (j ∈ T ∨ ∃ x ∈ F, x ∈ fr j) → g j ⊆ ex j := by
    intro j hj
    rcases (hg j hj).1 with ⟨x, hx, hxg⟩ | ⟨-, -, h⟩
    · rw [← hxg, singleton_subset_iff]
      exact hfr j hx
    · exact h.trans sdiff_subset
  refine ⟨g, hg, fun j j' hj hj' hne => ?_⟩
  rcases (hg j hj).1 with ⟨x, hx, hxg⟩ | ⟨hT, h, -⟩
  · rw [← hxg, disjoint_singleton_left]
    exact fun hx' => hne (hex hx (hsub j' hj' hx')).symm
  · rcases (hg j' hj').1 with ⟨x, hx, hxg⟩ | ⟨hT', h', -⟩
    · rw [← hxg, disjoint_singleton_right]
      exact fun hx' => hne (hex hx (hsub j hj hx'))
    · rw [h, h']
      exact hd j hT j' hT' hne

end Fragile

/-! ### The rules -/

section Rule

variable {n : ℕ} {Lk Le Lg : Type} [DecidableEq Lk] [DecidableEq Le] [DecidableEq Lg]

/-- The fragile locations of the location `j` in `FT(C)`. -/
def fragSites (frag : Fin (n + 2) → Finset Lg) (j : Fin (n + 2)) : Finset (Site n Lk Le Lg) :=
  (frag j).image (DagExRec.Site.gad (Lg := fun _ => Lg) j)

/-- **The criterion of Procedure 14.1 with fragile gadget locations** (Gottesman,
Definition 14.4 with Section 13.5): the faults `S` of the truncated extended rectangle of the
location `j` are at least `t + 1`, or one of them is a fragile location `frag j` of the gadget
of `j`. -/
def fragCount (frag : Fin (n + 2) → Finset Lg) (t : ℕ) :
    Fin (n + 2) → (Lk → Bool) → Finset (Site n Lk Le Lg) → Prop :=
  fun j _ S => t + 1 ≤ S.card ∨
    ∃ a ∈ frag j, DagExRec.Site.gad (Lg := fun _ => Lg) j a ∈ S

/-- The criterion is decidable. -/
instance fragCount.instDecidable (frag : Fin (n + 2) → Finset Lg) (t : ℕ) (j : Fin (n + 2))
    (cut : Lk → Bool) (S : Finset (Site n Lk Le Lg)) :
    Decidable (fragCount frag t j cut S) := by
  unfold fragCount
  infer_instance

omit [DecidableEq Lk] [DecidableEq Le] [DecidableEq Lg] in
/-- Without fragile locations the criterion is that of Definition 14.4. -/
theorem fragCount_empty (t : ℕ) (j : Fin (n + 2)) (cut : Lk → Bool)
    (S : Finset (Site n Lk Le Lg)) :
    fragCount (fun _ => (∅ : Finset Lg)) t j cut S ↔ t + 1 ≤ S.card := by
  simp [fragCount]

variable [Fintype Lk] [Fintype Le] [Fintype Lg] (W : DagExRec.Wiring (Fin (n + 2)) Lk)

/-- **The malignant sets with fragile locations**: the sets of `t + 1` non-fragile locations of the
extended rectangle of `j`, and the singletons of its fragile locations. -/
def fragMal (t : ℕ) (frag : Fin (n + 2) → Finset Lg) (j : Fin (n + 2)) :
    Finset (Finset (Site n Lk Le Lg)) :=
  (W.exRec j (fun _ => false) \ fragSites frag j).powersetCard (t + 1) ∪
    (fragSites frag j).image fun x => {x}

variable {W}

/-- The fragile locations of `j` lie in its extended rectangle. -/
theorem fragSites_subset_exRec (frag : Fin (n + 2) → Finset Lg) (j : Fin (n + 2)) :
    fragSites frag j ⊆ W.exRec (Le := Le) (Lg := fun _ => Lg) j fun _ => false := by
  intro x hx
  obtain ⟨a, -, rfl⟩ := mem_image.1 hx
  rw [DagExRec.Wiring.mem_exRec, DagExRec.Wiring.inExRec_gad]

/-- A fragile location of `j` lies in the extended rectangle of `j'` only when `j' = j`. -/
theorem eq_of_mem_fragSites_of_mem_exRec {frag : Fin (n + 2) → Finset Lg} {j j' : Fin (n + 2)}
    {x : Site n Lk Le Lg} (hx : x ∈ fragSites frag j) (hx' : x ∈ W.exRec j' fun _ => false) :
    j' = j := by
  obtain ⟨a, -, rfl⟩ := mem_image.1 hx
  rwa [DagExRec.Wiring.mem_exRec, DagExRec.Wiring.inExRec_gad, eq_comm] at hx'

variable (W)

/-- **A rule for the bad locations with the malignant sets `fragMal`**, whatever the fragile
locations are. -/
structure FragRule (t : ℕ) (Le Lg : Type) [Fintype Le] [DecidableEq Le] [Fintype Lg]
    [DecidableEq Lg] where
  /-- The bad locations of a fault path. -/
  bad : (Fin (n + 2) → Finset Lg) → Finset (Site n Lk Le Lg) → Finset (Fin (n + 2))
  /-- The bad locations of a fault path have pairwise disjoint malignant sets in it. -/
  exists_disjoint_witness : ∀ frag Φ, ∃ g : Fin (n + 2) → Finset (Site n Lk Le Lg),
    (∀ j ∈ bad frag Φ, g j ∈ fragMal W t frag j ∧ g j ⊆ Φ) ∧
      ∀ j ∈ bad frag Φ, ∀ j' ∈ bad frag Φ, j ≠ j' → Disjoint (g j) (g j')

namespace FragRule

variable {W} {t : ℕ}

/-- The rule for given fragile locations. -/
def rule (R : FragRule W t Le Lg) (frag : Fin (n + 2) → Finset Lg) : BadRule W Le Lg where
  bad := R.bad frag
  mal := fragMal W t frag
  mal_subset j S hS := by
    rcases mem_union.1 hS with hS | hS
    · exact (mem_powersetCard.1 hS).1.trans sdiff_subset
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hS
      exact singleton_subset_iff.2 (fragSites_subset_exRec frag j hx)
  exists_disjoint_witness := R.exists_disjoint_witness frag

variable (W t) in
/-- **Procedure 14.1 for the number of faults, together with the locations one of whose fragile
locations is faulty.** -/
def union (Le Lg : Type) [Fintype Le] [DecidableEq Le] [Fintype Lg] [DecidableEq Lg] :
    FragRule W t Le Lg where
  bad frag Φ := W.badBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t) Φ ∪
    univ.filter fun j => ∃ a ∈ frag j, DagExRec.Site.gad (Lg := fun _ => Lg) j a ∈ Φ
  exists_disjoint_witness frag Φ := by
    obtain ⟨g0, hg0, hd0⟩ := W.exists_disjoint_witness_full (Le := Le) (Lg := fun _ => Lg)
      (t := t) Φ
    obtain ⟨g, hg, hd⟩ := exists_disjoint_fragile_witness (F := Φ)
      (ex := fun j => W.exRec j fun _ => false) (fr := fragSites frag) (S := g0)
      (fragSites_subset_exRec frag) eq_of_mem_fragSites_of_mem_exRec
      (fun j hj => ⟨(mem_powersetCard.1 (hg0 j hj).1).1, (hg0 j hj).2⟩) hd0
    have hmem : ∀ j, (∃ a ∈ frag j, DagExRec.Site.gad (Lg := fun _ => Lg) j a ∈ Φ) ↔
        ∃ x ∈ Φ, x ∈ fragSites frag j := fun j =>
      ⟨fun ⟨a, ha, h⟩ => ⟨_, h, mem_image_of_mem _ ha⟩, fun ⟨x, hx, h⟩ => by
        obtain ⟨a, ha, rfl⟩ := mem_image.1 h
        exact ⟨a, ha, hx⟩⟩
    simp only [mem_union, mem_filter, mem_univ, true_and, hmem]
    refine ⟨g, fun j hj => ⟨?_, (hg j hj).2⟩, fun j hj j' hj' => hd j j' hj hj'⟩
    rcases (hg j hj).1 with ⟨x, hx, hxg⟩ | ⟨hT, h, hs⟩
    · exact mem_union_right _ (hxg ▸ mem_image_of_mem _ hx)
    · exact mem_union_left _ (mem_powersetCard.2 ⟨hs, h ▸ (mem_powersetCard.1 (hg0 j hT).1).2⟩)

variable (W t) in
/-- **Procedure 14.1 with the criterion `fragCount`.** -/
def criterion (Le Lg : Type) [Fintype Le] [DecidableEq Le] [Fintype Lg] [DecidableEq Lg] :
    FragRule W t Le Lg where
  bad frag := W.badBy (fragCount frag t)
  exists_disjoint_witness frag Φ := by
    have hfam : ∀ (j : Fin (n + 2)) (cut : Lk → Bool) (S : Finset (Site n Lk Le Lg)),
        fragCount frag t j cut S → ∃ U ∈ (univ \ fragSites frag j).powersetCard (t + 1) ∪
          (fragSites frag j).image fun x => {x}, U ⊆ S := by
      intro j cut S hS
      by_cases hf : ∃ y ∈ S, y ∈ fragSites frag j
      · obtain ⟨y, hyS, hy⟩ := hf
        exact ⟨{y}, mem_union_right _ (mem_image_of_mem _ hy), singleton_subset_iff.2 hyS⟩
      · rcases hS with hc | ⟨a, ha, haS⟩
        · obtain ⟨U, hUS, hU⟩ := exists_subset_card_eq hc
          exact ⟨U, mem_union_left _ (mem_powersetCard.2 ⟨fun y hy => mem_sdiff.2 ⟨mem_univ _,
            fun hy' => hf ⟨y, hUS hy, hy'⟩⟩, hU⟩), hUS⟩
        · exact absurd ⟨_, haS, mem_image_of_mem _ ha⟩ hf
    obtain ⟨g, hg, hd⟩ := W.exists_disjoint_witnessBy hfam Φ
    refine ⟨g, fun j hj => ⟨?_, (hg j hj).2.trans (W.faultsIn_subset _ _ _)⟩, hd⟩
    obtain ⟨hm, hs⟩ := hg j hj
    refine (mem_union.1 hm).elim (fun hm => mem_union_left _ ?_) (mem_union_right _)
    obtain ⟨hU, hc⟩ := mem_powersetCard.1 hm
    exact mem_powersetCard.2 ⟨fun x hx => mem_sdiff.2 ⟨W.mem_exRec.2
      (W.inExRec_mono (mem_filter.1 (hs hx)).2), (mem_sdiff.1 (hU hx)).2⟩, hc⟩

end FragRule

end Rule

/-! ### One level -/

/-- **One level of a tower with fragile gadget locations** (Gottesman, Sections 13.5, 14.3):
as `SimLevel`, with a set `frag j` of gadget locations of every location `j` of `C`, and the
simulation confined to the locations that the rule `R` declares bad for these fragile locations. -/
structure FragLevel {Loc₁ Out : Type*} [Fintype Out] {n : ℕ} {Lk Le Lg : Type} [Fintype Lk]
    [DecidableEq Lk] [Fintype Le] [DecidableEq Le] [Fintype Lg] [DecidableEq Lg]
    {W : DagExRec.Wiring (Fin (n + 2)) Lk} {t : ℕ} (N₁ : NoisyCircuit Loc₁ Out)
    (N₀ : NoisyCircuit (Fin (n + 2)) Out) (R : FragRule W t Le Lg) where
  /-- The location of `FT(C)` of each location of `N₁`. -/
  e : Loc₁ ↪ Site n Lk Le Lg
  /-- The fragile gadget locations of each location of `C`. -/
  frag : Fin (n + 2) → Finset Lg
  /-- Lemma 14.5: the faults of `N₁` are simulated by faults at the bad locations. -/
  sim : ∀ {F' : Finset Loc₁} (r : N₁.Real F'),
    ∃ r0 : N₀.Real (R.bad frag (F'.map e)), N₀.out r0 = N₁.out r

namespace FragLevel

variable {Loc₁ Out : Type*} [Fintype Out] {n : ℕ} {Lk Le Lg : Type} [Fintype Lk]
  [DecidableEq Lk] [Fintype Le] [DecidableEq Le] [Fintype Lg] [DecidableEq Lg]
  {W : DagExRec.Wiring (Fin (n + 2)) Lk} {t : ℕ} {N₁ : NoisyCircuit Loc₁ Out}
  {N₀ : NoisyCircuit (Fin (n + 2)) Out} {R : FragRule W t Le Lg} (H : FragLevel N₁ N₀ R)

/-- A level with fragile locations is a level of a tower of simulations. -/
def toSimLevel : SimLevel N₁ N₀ (R.rule H.frag) where
  e := H.e
  sim := H.sim

/-- **A level without fragile gadget locations** is a level for Procedure 14.1 with at most `t`
faults per extended rectangle: the criterion `fragCount` is that of Definition 14.4. -/
def toCount (H : FragLevel N₁ N₀ (FragRule.criterion W t Le Lg)) (h : H.frag = fun _ => ∅) :
    SimLevel N₁ N₀ (BadRule.count W t Le Lg) where
  e := H.e
  sim {F'} r := by
    have hB : (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t :
        Fin (n + 2) → (Lk → Bool) → Finset (Site n Lk Le Lg) → Prop) = fragCount H.frag t := by
      funext j cut S
      rw [h]
      exact propext (fragCount_empty t j cut S).symm
    have hb : (BadRule.count W t Le Lg).bad (F'.map H.e) =
        (FragRule.criterion W t Le Lg).bad H.frag (F'.map H.e) := by
      change W.badBy _ _ = W.badBy _ _
      congr!
    rw [hb]
    exact H.sim r

/-- The locations of the level in the extended rectangle of the location `j` of `C`. -/
noncomputable def exRecPre (j : Fin (n + 2)) : Finset Loc₁ :=
  H.toSimLevel.exRecPre j

variable {H} in
/-- Membership in the extended rectangle of `j`. -/
theorem mem_exRecPre_iff {j : Fin (n + 2)} {x : Loc₁} :
    x ∈ H.exRecPre j ↔ H.e x ∈ W.exRec (Le := Le) (Lg := fun _ => Lg) j fun _ => false :=
  H.toSimLevel.mem_exRecPre

/-- The extended rectangle of `j` has at most as many locations of the level as locations of
`FT(C)`. -/
theorem card_exRecPre_le (j : Fin (n + 2)) :
    #(H.exRecPre j) ≤ #(W.exRec (Le := Le) (Lg := fun _ => Lg) j fun _ => false) :=
  H.toSimLevel.card_exRecPre_le j

variable [Fintype Loc₁]

/-- The locations of the level at the fragile gadget locations of the location `j` of `C`. -/
def fragPre (j : Fin (n + 2)) : Finset Loc₁ :=
  univ.filter fun x => ∃ a ∈ H.frag j, H.e x = DagExRec.Site.gad (Lg := fun _ => Lg) j a

variable {H}

/-- Membership in the fragile locations of `j`. -/
theorem mem_fragPre_iff {j : Fin (n + 2)} {x : Loc₁} :
    x ∈ H.fragPre j ↔ ∃ a ∈ H.frag j, H.e x = DagExRec.Site.gad (Lg := fun _ => Lg) j a := by
  simp [fragPre]

/-- A location is fragile exactly when its location of `FT(C)` is. -/
theorem mem_fragPre_iff_mem_fragSites {j : Fin (n + 2)} {x : Loc₁} :
    x ∈ H.fragPre j ↔ H.e x ∈ fragSites H.frag j := by
  simp only [mem_fragPre_iff, fragSites, mem_image, eq_comm]

variable (H)

/-- The fragile locations of `j` lie in its extended rectangle. -/
theorem fragPre_subset_exRecPre (j : Fin (n + 2)) : H.fragPre j ⊆ H.exRecPre j := fun _ hx =>
  mem_exRecPre_iff.2 (fragSites_subset_exRec _ _ (mem_fragPre_iff_mem_fragSites.1 hx))

/-- A fragile location of `j` lies in the extended rectangle of `j'` only when `j' = j`. -/
theorem eq_of_mem_fragPre_of_mem_exRecPre {j j' : Fin (n + 2)} {x : Loc₁}
    (hx : x ∈ H.fragPre j) (hx' : x ∈ H.exRecPre j') : j' = j :=
  eq_of_mem_fragSites_of_mem_exRec (mem_fragPre_iff_mem_fragSites.1 hx) (mem_exRecPre_iff.1 hx')

variable [DecidableEq Loc₁]

/-- **The malignant sets of a location**: the sets of `t + 1` non-fragile locations of its extended
rectangle, and the singletons of its fragile locations. -/
noncomputable def malignant (j : Fin (n + 2)) : Finset (Finset Loc₁) :=
  (H.exRecPre j \ H.fragPre j).powersetCard (t + 1) ∪ (H.fragPre j).image fun x => {x}

/-- The malignant sets of the level reduction are those of the level. -/
theorem malPre_subset_malignant (j : Fin (n + 2)) :
    H.toSimLevel.malPre j ⊆ H.malignant j := by
  intro S hS
  rcases mem_union.1 (H.toSimLevel.mem_malPre.1 hS) with h | h
  · obtain ⟨hs, hc⟩ := mem_powersetCard.1 h
    rw [card_map] at hc
    refine mem_union_left _ (mem_powersetCard.2 ⟨fun x hx => ?_, hc⟩)
    have hx := mem_sdiff.1 (hs (mem_map_of_mem _ hx))
    exact mem_sdiff.2 ⟨mem_exRecPre_iff.2 hx.1, fun h => hx.2 (mem_fragPre_iff_mem_fragSites.1 h)⟩
  · obtain ⟨y, hy, hS⟩ := mem_image.1 h
    obtain ⟨x, -, rfl⟩ := mem_map.1 (hS ▸ mem_singleton_self y : y ∈ S.map H.toSimLevel.e)
    refine mem_union_right _ (mem_image.2 ⟨x, mem_fragPre_iff_mem_fragSites.2 hy, ?_⟩)
    exact map_injective H.e ((map_singleton _ _).trans hS)

omit [DecidableEq Loc₁] in
/-- **The rate of a simulated location** (Gottesman, Theorem 14.6): at most
`C(A, t + 1) q ^ (t + 1)` plus the rates of its fragile locations, `q` a bound of the rates of
the non-fragile locations of its extended rectangle, of at most `A` locations. -/
theorem rate_le {A : ℕ} (hA : ∀ j, #(H.exRecPre j) ≤ A) {p : Loc₁ → ℝ} {q : ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hq0 : 0 ≤ q) (j : Fin (n + 2))
    (hq : ∀ x ∈ H.exRecPre j, x ∉ H.fragPre j → p x ≤ q) :
    H.toSimLevel.levelReduction.rate p j ≤
      A.choose (t + 1) * q ^ (t + 1) + ∑ x ∈ H.fragPre j, p x := by
  classical
  refine (sum_le_sum_of_subset_of_nonneg (H.malPre_subset_malignant j) fun _ _ _ =>
    prod_nonneg fun x _ => hp0 x).trans (sum_prod_union_singletons_le ?_ hp0 hq0 fun S hS => ?_)
  · rw [card_powersetCard]
    exact Nat.choose_le_choose _
      ((card_le_card sdiff_subset).trans (hA j))
  · obtain ⟨hS, hc⟩ := mem_powersetCard.1 hS
    exact ⟨hc, fun x hx => hq x (mem_sdiff.1 (hS hx)).1 (mem_sdiff.1 (hS hx)).2⟩

/-- **One level maps the two rates by `fragStep`** (Gottesman, Theorem 14.6 with two kinds of
locations): when the locations without fragile part are the ordinary ones, the non-fragile
locations of every extended rectangle are ordinary, and the fragile locations of a location are at
most one injection and `N` ordinary locations. -/
theorem profileReduces {A N : ℕ} (hA : ∀ j, #(H.exRecPre j) ≤ A) (kind' : Loc₁ → Bool)
    (kind : Fin (n + 2) → Bool)
    (hfrag : ∀ j, kind j = false → H.frag j = ∅)
    (hord : ∀ j, ∀ x ∈ H.exRecPre j, x ∉ H.fragPre j → kind' x = false)
    (hone : ∀ j, #((H.fragPre j).filter fun x => kind' x = true) ≤ 1)
    (hN : ∀ j, #((H.fragPre j).filter fun x => kind' x = false) ≤ N)
    (I : Type*) [Fintype I] {r : Bool → ℝ} (hr : 0 ≤ r) :
    ProfileReduces I N₁ N₀ kind' kind r (fragStep (A.choose (t + 1)) N t r) := by
  refine H.toSimLevel.levelReduction.profileReduces fun j => ?_
  refine (H.rate_le hA (fun x => hr _) (hr false) j fun x hx hx' => by
    rw [hord j x hx hx']).trans ?_
  exact add_sum_le_fragStep hr _ t (fun hk => by simp [fragPre, hfrag j hk]) (hone j) (hN j)

end FragLevel

/-! ### The tower -/

/-- **`l` levels of a tower with fragile locations** (Gottesman, Theorem 10.4 with
Theorems 14.6, 14.7 and Section 13.5, `t = 1`): noise of rate `p` with `C(A, 2) p ≤ 1 / 2` on
the level `l` is simulated by noise on the level `0` whose ordinary locations have the rate
`(C(A, 2) p) ^ (2 ^ l) / C(A, 2)` and whose injections have the rate `(2 N + 3) p`. -/
theorem FragLevel.exists_advNoise_zero {Out : Type*} [Fintype Out] {n : ℕ → ℕ}
    {Lk Le Lg : ℕ → Type} [∀ k, Fintype (Lk k)] [∀ k, DecidableEq (Lk k)] [∀ k, Fintype (Le k)]
    [∀ k, DecidableEq (Le k)] [∀ k, Fintype (Lg k)] [∀ k, DecidableEq (Lg k)]
    {W : ∀ k, DagExRec.Wiring (Fin (n k + 2)) (Lk k)} {R : ∀ k, FragRule (W k) 1 (Le k) (Lg k)}
    {Nc : ∀ k, NoisyCircuit (Fin (n k + 2)) Out}
    (H : ∀ k, FragLevel (Nc (k + 1)) (Nc k) (R k)) (kind : ∀ k, Fin (n k + 2) → Bool)
    (hfrag : ∀ k j, kind k j = false → (H k).frag j = ∅)
    (hord : ∀ k j, ∀ x ∈ (H k).exRecPre j, x ∉ (H k).fragPre j → kind (k + 1) x = false)
    {N : ℕ} (hone : ∀ k j, #(((H k).fragPre j).filter fun x => kind (k + 1) x = true) ≤ 1)
    (hN : ∀ k j, #(((H k).fragPre j).filter fun x => kind (k + 1) x = false) ≤ N)
    {A : ℕ} (hA2 : 2 ≤ A)
    (hA : ∀ k j, #((W k).exRec (Le := Le k) (Lg := fun _ => Lg k) j fun _ => false) ≤ A)
    {I : Type*} [Fintype I] {p : ℝ} (hp0 : 0 ≤ p) (hp : (A.choose 2 : ℝ) * p ≤ 1 / 2) (l : ℕ)
    (ν : AdvNoise (Nc l) I) (hν : ∀ L, ν.rate L ≤ p) :
    ∃ ν₀ : AdvNoise (Nc 0) I, ν₀.out = ν.out ∧
      ∀ L, ν₀.rate L ≤ if kind 0 L = true then (2 * N + 3) * p
        else 1 / (A.choose 2 : ℝ) * ((A.choose 2 : ℝ) * p) ^ 2 ^ l := by
  have hC : (0 : ℝ) < A.choose 2 := by exact_mod_cast Nat.choose_pos hA2
  have hx : (0 : Bool → ℝ) ≤ fun _ => p := fun _ => hp0
  obtain ⟨ν₀, hout, hrate⟩ := exists_advNoise_zero_of_profileReduces
    (N := Nc) (I := I) (kind := kind)
    (F := fragStep (A.choose 2) N 1) (mapsTo_fragStep hC.le (Nat.cast_nonneg N) 1)
    (fun k r hr => (H k).profileReduces (fun j => ((H k).card_exRecPre_le j).trans (hA k j))
      (kind (k + 1)) (kind k) (hfrag k) (hord k) (hone k) (hN k) I hr) l (fun _ => p) hx ν hν
  refine ⟨ν₀, hout, fun L => (hrate L).trans ?_⟩
  split_ifs with hk
  · rw [hk]
    refine (iterate_fragStep_true_le hC (Nat.cast_nonneg N) hx hp l).trans (le_of_eq ?_)
    ring
  · rw [Bool.eq_false_iff.2 hk, iterate_fragStep_false hC.ne']

end HilbertMB
