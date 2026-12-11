/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertMemoryViewNoise
import FTQCLean.FT.Threshold.ThresholdSurface

/-!
# One level of a tower with fragile gadget locations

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

Everything here is generic in the circuits: the structure `CMLevelF` extends
`HilbertMB.CMLevelV` (the case `frag = fun _ => ∅`).

## Main declarations

* `HilbertMB.fragBad`, `HilbertMB.CMLevelF`: one level with fragile gadget locations.
* `HilbertMB.CMLevelF.levelReduction`: its level reduction, from
  `HilbertMB.CMLevelF.exists_disjoint_witness`.
* `HilbertMB.CMLevelF.rate_le`, `HilbertMB.CMLevelF.profileReduces`: the rates of the simulated
  locations, by kind.
* `HilbertMB.fragStep`, `HilbertMB.iterate_fragStep_false`, `HilbertMB.iterate_fragStep_true_le`:
  the map of the two rates and its iterates.
* `HilbertMB.exists_advNoise_zero_cmTowerF`: `l` levels of a tower.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip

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

/-! ### One level -/

section Level

variable {Out : Type} [Fintype Out] [DecidableEq Out]
  {n : ℕ} {B Lb M : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb] [Fintype M]
  [DecidableEq M] {Lk Le Lg : Type} [Fintype Lk] [DecidableEq Lk] [Fintype Le] [DecidableEq Le]
  [Fintype Lg] [DecidableEq Lg]

/-- **The locations with a faulty fragile gadget location**: the locations `j` of `C` such that
the fault path `F'` of `C'`, laid out by `e`, contains one of the gadget locations `frag j`. -/
def fragBad {n' : ℕ} (e : Fin (n' + 2) ↪ Site n Lk Le Lg) (frag : Fin (n + 2) → Finset Lg)
    (F' : Finset (Fin (n' + 2))) : Finset (Fin (n + 2)) :=
  univ.filter fun j => ∃ a ∈ frag j, DagExRec.Site.gad (Lg := fun _ => Lg) j a ∈ F'.map e

/-- **One level of a tower with fragile gadget locations** (Gottesman, Sections 13.5, 14.3):
as `CMLevelV`, with a set `frag j` of gadget locations of every location `j` of `C`, and the
simulation confined to the bad locations of Procedure 14.1 together with the locations one of
whose fragile gadget locations is faulty. -/
structure CMLevelF {n' : ℕ} {B' Lb' M' : Type} [Fintype B'] [DecidableEq B'] [Fintype Lb']
    [DecidableEq Lb'] [Fintype M'] [DecidableEq M'] (C' : CMCircuit n' (B' → Lb') M' Out)
    (blk' : Fin (n' + 2) → Finset B') (C : CMCircuit n (B → Lb) M Out) (Λ : Layout n B Lk)
    (t : ℕ) (Le Lg : Type) [Fintype Le] [DecidableEq Le] [Fintype Lg] [DecidableEq Lg] where
  /-- The location of `FT(C)` of each location of `C'`. -/
  e : Fin (n' + 2) ↪ Site n Lk Le Lg
  /-- The fragile gadget locations of each location of `C`. -/
  frag : Fin (n + 2) → Finset Lg
  /-- Lemma 14.5 into the class, the locations with a faulty fragile location counted bad. -/
  sim : ∀ {F' : Finset (Fin (n' + 2))} (r : C'.AnyViewRealization blk' F'),
    ∃ r0 : C.AnyViewRealization Λ.blk
      (Λ.W.badBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t) (F'.map e) ∪
        fragBad e frag F'),
      r0.real.toViewRealization.out = r.real.toViewRealization.out

namespace CMLevelF

variable {n' : ℕ} {B' Lb' M' : Type} [Fintype B'] [DecidableEq B'] [Fintype Lb'] [DecidableEq Lb']
  [Fintype M'] [DecidableEq M'] {C' : CMCircuit n' (B' → Lb') M' Out}
  {blk' : Fin (n' + 2) → Finset B'} {C : CMCircuit n (B → Lb) M Out} {Λ : Layout n B Lk}
  {t : ℕ}

/-- The locations of `C'` in the exRec of the location `j` of `C`. -/
def exRecPre (H : CMLevelF C' blk' C Λ t Le Lg) (j : Fin (n + 2)) : Finset (Fin (n' + 2)) :=
  univ.filter fun x => H.e x ∈ Λ.W.exRec (Le := Le) (Lg := fun _ => Lg) j fun _ => false

/-- The locations of `C'` at the fragile gadget locations of the location `j` of `C`. -/
def fragPre (H : CMLevelF C' blk' C Λ t Le Lg) (j : Fin (n + 2)) : Finset (Fin (n' + 2)) :=
  univ.filter fun x => ∃ a ∈ H.frag j, H.e x = DagExRec.Site.gad (Lg := fun _ => Lg) j a

omit [Fintype Out] in
/-- The fragile locations of `j` lie in its exRec. -/
theorem fragPre_subset_exRecPre (H : CMLevelF C' blk' C Λ t Le Lg) (j : Fin (n + 2)) :
    H.fragPre j ⊆ H.exRecPre j := by
  intro x hx
  obtain ⟨a, -, ha⟩ := (mem_filter.1 hx).2
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  rw [ha, DagExRec.Wiring.mem_exRec, DagExRec.Wiring.inExRec_gad]

omit [Fintype Out] in
/-- The exRec of `j` has at most as many locations of `C'` as locations of `FT(C)`. -/
theorem card_exRecPre_le (H : CMLevelF C' blk' C Λ t Le Lg) (j : Fin (n + 2)) :
    #(H.exRecPre j) ≤ #(Λ.W.exRec (Le := Le) (Lg := fun _ => Lg) j fun _ => false) :=
  card_le_card_of_injOn H.e (fun _ hx => (mem_filter.1 hx).2) H.e.injective.injOn

/-- **The malignant sets of a location**: the sets of `t + 1` non-fragile locations of its
exRec, and the singletons of its fragile locations. -/
def malignant (H : CMLevelF C' blk' C Λ t Le Lg) (j : Fin (n + 2)) :
    Finset (Finset (Fin (n' + 2))) :=
  (H.exRecPre j \ H.fragPre j).powersetCard (t + 1) ∪ (H.fragPre j).image fun x => {x}

omit [Fintype Out] in
/-- A fragile location of `j` lies in the exRec of `j'` only when `j' = j`. -/
theorem eq_of_mem_fragPre_of_mem_exRecPre (H : CMLevelF C' blk' C Λ t Le Lg)
    {j j' : Fin (n + 2)} {x : Fin (n' + 2)} (hx : x ∈ H.fragPre j) (hx' : x ∈ H.exRecPre j') :
    j' = j := by
  obtain ⟨a, -, ha⟩ := (mem_filter.1 hx).2
  have h := (mem_filter.1 hx').2
  rwa [ha, DagExRec.Wiring.mem_exRec, DagExRec.Wiring.inExRec_gad, eq_comm] at h

omit [Fintype Out] [Fintype Lk] in
/-- A location is in `fragBad` exactly when the fault path meets its fragile locations. -/
theorem mem_fragBad_iff (H : CMLevelF C' blk' C Λ t Le Lg) (F' : Finset (Fin (n' + 2)))
    (j : Fin (n + 2)) : j ∈ fragBad H.e H.frag F' ↔ ∃ x ∈ F', x ∈ H.fragPre j := by
  simp only [fragBad, fragPre, mem_filter, mem_univ, true_and, mem_map]
  constructor
  · rintro ⟨a, ha, x, hx, hxa⟩
    exact ⟨x, hx, a, ha, hxa⟩
  · rintro ⟨x, hx, a, ha, hxa⟩
    exact ⟨a, ha, x, hx, hxa⟩

omit [Fintype Out] in
/-- **The bad locations have pairwise disjoint malignant witnesses in the fault path**
(Procedure 14.1 with fragile locations). -/
theorem exists_disjoint_witness (H : CMLevelF C' blk' C Λ t Le Lg)
    (F' : Finset (Fin (n' + 2))) :
    ∃ g : Fin (n + 2) → Finset (Fin (n' + 2)),
      (∀ j ∈ Λ.W.badBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t)
          (F'.map H.e) ∪ fragBad H.e H.frag F', g j ∈ H.malignant j ∧ g j ⊆ F') ∧
        ∀ j ∈ Λ.W.badBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t)
            (F'.map H.e) ∪ fragBad H.e H.frag F',
          ∀ j' ∈ Λ.W.badBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t)
              (F'.map H.e) ∪ fragBad H.e H.frag F', j ≠ j' → Disjoint (g j) (g j') := by
  classical
  obtain ⟨g0, hg0, hd0⟩ := Λ.W.exists_disjoint_witness_full (Le := Le) (Lg := fun _ => Lg)
    (t := t) (F'.map H.e)
  let g : Fin (n + 2) → Finset (Fin (n' + 2)) := fun j =>
    if h : ∃ x ∈ F', x ∈ H.fragPre j then {h.choose} else F'.filter fun x => H.e x ∈ g0 j
  have hbad : ∀ j ∈ Λ.W.badBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t)
      (F'.map H.e) ∪ fragBad H.e H.frag F', ¬ (∃ x ∈ F', x ∈ H.fragPre j) →
      j ∈ Λ.W.badBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t)
        (F'.map H.e) := fun j hj h =>
    (mem_union.1 hj).resolve_right fun hf => h ((H.mem_fragBad_iff F' j).1 hf)
  have hG : ∀ j ∈ Λ.W.badBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t)
      (F'.map H.e), (F'.filter fun x => H.e x ∈ g0 j) ∈ (H.exRecPre j).powersetCard (t + 1) := by
    intro j hj
    obtain ⟨hgm, hgs⟩ := hg0 j hj
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.1 hgm
    have hmap : (F'.filter fun x => H.e x ∈ g0 j).map H.e = g0 j := by
      ext y
      simp only [mem_map, mem_filter]
      constructor
      · rintro ⟨x, ⟨-, hx⟩, rfl⟩
        exact hx
      · intro hy
        obtain ⟨x, hx, rfl⟩ := mem_map.1 (hgs hy)
        exact ⟨x, ⟨hx, hy⟩, rfl⟩
    refine mem_powersetCard.2 ⟨fun x hx => ?_, ?_⟩
    · exact mem_filter.2 ⟨mem_univ _, hsub (mem_filter.1 hx).2⟩
    · rw [← card_map H.e, hmap, hcard]
  have hsub : ∀ j ∈ Λ.W.badBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t)
      (F'.map H.e) ∪ fragBad H.e H.frag F', g j ⊆ H.exRecPre j := by
    intro j hj
    by_cases h : ∃ x ∈ F', x ∈ H.fragPre j
    · simp only [g, dite_eq_left h, singleton_subset_iff]
      exact H.fragPre_subset_exRecPre j h.choose_spec.2
    · simp only [g, dite_eq_right h]
      exact (mem_powersetCard.1 (hG j (hbad j hj h))).1
  refine ⟨g, fun j hj => ?_, fun j hj j' hj' hne => ?_⟩
  · by_cases h : ∃ x ∈ F', x ∈ H.fragPre j
    · simp only [g, dite_eq_left h, singleton_subset_iff]
      exact ⟨mem_union_right _ (mem_image_of_mem _ h.choose_spec.2), h.choose_spec.1⟩
    · simp only [g, dite_eq_right h]
      refine ⟨mem_union_left _ ?_, filter_subset _ _⟩
      obtain ⟨hs, hc⟩ := mem_powersetCard.1 (hG j (hbad j hj h))
      refine mem_powersetCard.2 ⟨fun x hx => mem_sdiff.2 ⟨hs hx, fun hf => h ?_⟩, hc⟩
      exact ⟨x, (mem_filter.1 hx).1, hf⟩
  · rw [disjoint_left]
    intro x hx hx'
    by_cases h : ∃ x ∈ F', x ∈ H.fragPre j
    · simp only [g, dite_eq_left h, mem_singleton] at hx
      subst hx
      exact hne (H.eq_of_mem_fragPre_of_mem_exRecPre h.choose_spec.2 (hsub j' hj' hx')).symm
    by_cases h' : ∃ x ∈ F', x ∈ H.fragPre j'
    · simp only [g, dite_eq_left h', mem_singleton] at hx'
      subst hx'
      exact hne (H.eq_of_mem_fragPre_of_mem_exRecPre h'.choose_spec.2 (hsub j hj hx))
    simp only [g, dite_eq_right h, dite_eq_right h', mem_filter] at hx hx'
    exact disjoint_left.1 (hd0 j (hbad j hj h) j' (hbad j' hj' h') hne) hx.2 hx'.2

/-- **The level reduction of one level with fragile locations** (Gottesman, Lemma 14.5,
Theorem 14.6, Procedure 14.1). -/
noncomputable def levelReduction (H : CMLevelF C' blk' C Λ t Le Lg) :
    LevelReduction (C'.noisyViewAny blk') (C.noisyViewAny Λ.blk) where
  bad F' := Λ.W.badBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t)
    (F'.map H.e) ∪ fragBad H.e H.frag F'
  malignant := H.malignant
  sim r := H.sim r
  exists_disjoint_witness := H.exists_disjoint_witness

/-- **The rate of a simulated location** (Gottesman, Theorem 14.6): at most
`C(A, t + 1) q ^ (t + 1)` plus the rates of its fragile locations, `q` a bound of the rates of
the non-fragile locations of its exRec, of at most `A` locations. -/
theorem rate_le (H : CMLevelF C' blk' C Λ t Le Lg) {A : ℕ}
    (hA : ∀ j, #(Λ.W.exRec (Le := Le) (Lg := fun _ => Lg) j fun _ => false) ≤ A)
    {p : Fin (n' + 2) → ℝ} {q : ℝ} (hp0 : ∀ x, 0 ≤ p x) (hq0 : 0 ≤ q) (j : Fin (n + 2))
    (hq : ∀ x ∈ H.exRecPre j, x ∉ H.fragPre j → p x ≤ q) :
    H.levelReduction.rate p j ≤ A.choose (t + 1) * q ^ (t + 1) + ∑ x ∈ H.fragPre j, p x := by
  classical
  set P := (H.exRecPre j \ H.fragPre j).powersetCard (t + 1)
  set Q := (H.fragPre j).image fun x => ({x} : Finset (Fin (n' + 2)))
  have hnn : ∀ S : Finset (Fin (n' + 2)), 0 ≤ ∏ x ∈ S, p x := fun S => prod_nonneg fun x _ => hp0 x
  have hsplit : H.levelReduction.rate p j ≤ (∑ S ∈ P, ∏ x ∈ S, p x) + ∑ S ∈ Q, ∏ x ∈ S, p x := by
    have h := sum_union_inter (s₁ := P) (s₂ := Q) (f := fun S => ∏ x ∈ S, p x)
    have h0 : 0 ≤ ∑ S ∈ P ∩ Q, ∏ x ∈ S, p x := sum_nonneg fun S _ => hnn S
    change ∑ S ∈ P ∪ Q, ∏ x ∈ S, p x ≤ _
    linarith
  have hP : ∑ S ∈ P, ∏ x ∈ S, p x ≤ A.choose (t + 1) * q ^ (t + 1) := by
    calc ∑ S ∈ P, ∏ x ∈ S, p x ≤ ∑ _S ∈ P, q ^ (t + 1) := by
          refine sum_le_sum fun S hS => ?_
          obtain ⟨hS, hc⟩ := mem_powersetCard.1 hS
          rw [← hc, ← prod_const]
          refine prod_le_prod₀ (fun x _ => hp0 x) fun x hx => ?_
          obtain ⟨h1, h2⟩ := mem_sdiff.1 (hS hx)
          exact hq x h1 h2
      _ = #P * q ^ (t + 1) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ A.choose (t + 1) * q ^ (t + 1) := by
          gcongr
          calc #P = (#(H.exRecPre j \ H.fragPre j)).choose (t + 1) := card_powersetCard _ _
            _ ≤ A.choose (t + 1) := Nat.choose_le_choose _
              ((card_le_card sdiff_subset).trans ((H.card_exRecPre_le j).trans (hA j)))
  have hQ : ∑ S ∈ Q, ∏ x ∈ S, p x = ∑ x ∈ H.fragPre j, p x := by
    rw [sum_image fun x _ y _ h => singleton_injective h]
    simp only [prod_singleton]
  linarith

/-- **One level maps the two rates by `fragStep`** (Gottesman, Theorem 14.6 with two kinds of
locations): when the locations without fragile part are the ordinary ones, the non-fragile
locations of every exRec are ordinary, and the fragile locations of a location are at most one
injection and `N` ordinary locations. -/
theorem profileReduces (H : CMLevelF C' blk' C Λ t Le Lg) {A N : ℕ}
    (hA : ∀ j, #(Λ.W.exRec (Le := Le) (Lg := fun _ => Lg) j fun _ => false) ≤ A)
    (kind' : Fin (n' + 2) → Bool) (kind : Fin (n + 2) → Bool)
    (hfrag : ∀ j, kind j = false → H.frag j = ∅)
    (hord : ∀ j, ∀ x ∈ H.exRecPre j, x ∉ H.fragPre j → kind' x = false)
    (hone : ∀ j, #((H.fragPre j).filter fun x => kind' x = true) ≤ 1)
    (hN : ∀ j, #((H.fragPre j).filter fun x => kind' x = false) ≤ N)
    (I : Type*) [Fintype I] {r : Bool → ℝ} (hr : 0 ≤ r) :
    ProfileReduces I (C'.noisyViewAny blk') (C.noisyViewAny Λ.blk) kind' kind r
      (fragStep (A.choose (t + 1)) N t r) := by
  classical
  refine H.levelReduction.profileReduces fun j => ?_
  refine (H.rate_le hA (fun x => hr _) (hr false) j fun x hx hx' => by
    rw [hord j x hx hx']).trans ?_
  cases hk : kind j
  · simp [fragPre, hfrag j hk, fragStep]
  · rw [← sum_filter_add_sum_filter_not (H.fragPre j) fun x => kind' x = true]
    have h1 : ∑ x ∈ (H.fragPre j).filter (fun x => kind' x = true), r (kind' x) ≤ r true := by
      calc _ = ∑ _x ∈ (H.fragPre j).filter (fun x => kind' x = true), r true :=
            sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2]
        _ = #((H.fragPre j).filter fun x => kind' x = true) * r true := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ 1 * r true := by gcongr; exacts [hr true, by exact_mod_cast hone j]
        _ = r true := one_mul _
    have h2 : ∑ x ∈ (H.fragPre j).filter (fun x => ¬ kind' x = true), r (kind' x) ≤
        N * r false := by
      calc _ = ∑ _x ∈ (H.fragPre j).filter (fun x => ¬ kind' x = true), r false :=
            sum_congr rfl fun x hx => by
              rw [Bool.eq_false_iff.2 (mem_filter.1 hx).2]
        _ = #((H.fragPre j).filter fun x => ¬ kind' x = true) * r false := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ N * r false := by
            gcongr
            · exact hr false
            · simpa using hN j
    simp only [fragStep]
    linarith

end CMLevelF

end Level

/-! ### The tower -/

section Tower

variable {Out : Type} [Fintype Out] [DecidableEq Out] {n : ℕ → ℕ}
  {B Lb M Lk Le Lg : ℕ → Type} [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)]
  [∀ k, Fintype (Lb k)] [∀ k, DecidableEq (Lb k)]
  [∀ k, Fintype (M k)] [∀ k, DecidableEq (M k)]
  [∀ k, Fintype (Lk k)] [∀ k, Fintype (Le k)] [∀ k, DecidableEq (Le k)]
  [∀ k, Fintype (Lg k)] [∀ k, DecidableEq (Lg k)]
  [∀ k, DecidableEq (Lk k)]

/-- **`l` levels of a tower with fragile locations** (Gottesman, Theorem 10.4 with
Theorems 14.6, 14.7 and Section 13.5, `t = 1`): noise of rate `p` with `C(A, 2) p ≤ 1 / 2` on
the level `l` is simulated by noise on the level `0` whose ordinary locations have the rate
`(C(A, 2) p) ^ (2 ^ l) / C(A, 2)` and whose injections have the rate `(2 N + 3) p`. -/
theorem exists_advNoise_zero_cmTowerF (C : ∀ k, CMCircuit (n k) (B k → Lb k) (M k) Out)
    (Λ : ∀ k, Layout (n k) (B k) (Lk k))
    (H : ∀ k, CMLevelF (C (k + 1)) (Λ (k + 1)).blk (C k) (Λ k) 1 (Le k) (Lg k))
    (kind : ∀ k, Fin (n k + 2) → Bool)
    (hfrag : ∀ k j, kind k j = false → (H k).frag j = ∅)
    (hord : ∀ k j, ∀ x ∈ (H k).exRecPre j, x ∉ (H k).fragPre j → kind (k + 1) x = false)
    {N : ℕ} (hone : ∀ k j, #(((H k).fragPre j).filter fun x => kind (k + 1) x = true) ≤ 1)
    (hN : ∀ k j, #(((H k).fragPre j).filter fun x => kind (k + 1) x = false) ≤ N)
    {A : ℕ} (hA2 : 2 ≤ A)
    (hA : ∀ k j, #((Λ k).W.exRec (Le := Le k) (Lg := fun _ => Lg k) j fun _ => false) ≤ A)
    {I : Type*} [Fintype I] {p : ℝ} (hp0 : 0 ≤ p) (hp : (A.choose 2 : ℝ) * p ≤ 1 / 2) (l : ℕ)
    (ν : AdvNoise ((C l).noisyViewAny (Λ l).blk) I) (hν : ∀ L, ν.rate L ≤ p) :
    ∃ ν₀ : AdvNoise ((C 0).noisyViewAny (Λ 0).blk) I, ν₀.out = ν.out ∧
      ∀ L, ν₀.rate L ≤ if kind 0 L = true then (2 * N + 3) * p
        else 1 / (A.choose 2 : ℝ) * ((A.choose 2 : ℝ) * p) ^ 2 ^ l := by
  classical
  have hC : (0 : ℝ) < A.choose 2 := by exact_mod_cast Nat.choose_pos hA2
  have hx : (0 : Bool → ℝ) ≤ fun _ => p := fun _ => hp0
  obtain ⟨ν₀, hout, hrate⟩ := exists_advNoise_zero_of_profileReduces
    (N := fun k => (C k).noisyViewAny (Λ k).blk) (I := I) (kind := kind)
    (F := fragStep (A.choose 2) N 1) (mapsTo_fragStep hC.le (Nat.cast_nonneg N) 1)
    (fun k r hr => (H k).profileReduces (hA k) (kind (k + 1)) (kind k) (hfrag k) (hord k)
      (hone k) (hN k) I hr) l (fun _ => p) hx ν hν
  refine ⟨ν₀, hout, fun L => (hrate L).trans ?_⟩
  split_ifs with hk
  · rw [hk]
    refine (iterate_fragStep_true_le hC (Nat.cast_nonneg N) hx hp l).trans (le_of_eq ?_)
    ring
  · rw [Bool.eq_false_iff.2 hk, iterate_fragStep_false hC.ne']

end Tower

end HilbertMB
