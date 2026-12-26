/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Fibonacci.EncodedRun
import FTQCLean.FT.Threshold.Fibonacci.Tests

/-!
# The noise of the simulated circuit

Under local stochastic noise of the locations of the encoded circuit `FibonacciScheme.encode`, the
locations of `D` with a fault are locally stochastic (`FibonacciScheme.cov_track`). A location of
`D` has a fault only if

* the error of one of its tests, in one of the two pictures, is not corrected, or
* no attempt at one of its own Bell pairs is accepted, or
* no attempt at a Bell pair holding one of its qubits is accepted.

Each of these four classes consists of two events. For a set of locations with events of one class,
the events depend on different Bell pairs and locations, so that their weights multiply; for a set
with events of different classes the most frequent class has at least a quarter of the locations
(`WeightedCover.cov_classes`).

## Main statements

* `WeightedCover.cov_classes`: the choice of the most frequent class.
* `FibonacciScheme.cov_sources`: quasi-independence of the errors of all Bell pairs and locations.
* `FibonacciScheme.cov_track`: the simulated noise.

Source: P. Aliferis and J. Preskill, *Fibonacci scheme for fault-tolerant quantum computation*,
arXiv:0809.5063, Section IV; D. Gottesman, *Surviving as a Quantum Computer in a Classical World*
(draft of 31 March 2026), Section 13.1 and Theorem 14.6.
-/

open Finset WeightedCover CSSTower
open scoped ENNReal

namespace WeightedCover

/-- Some class has at least the average number of elements. -/
theorem exists_card_le_card_mul_fiber {K σ : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    [Fintype σ] (f : σ → K) : ∃ c, Fintype.card σ ≤ Fintype.card K * #{s | f s = c} := by
  by_contra! h
  have h1 := sum_lt_sum_of_nonempty (univ_nonempty (α := K)) fun c _ => h c
  rw [← mul_sum, ← card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ)
    (fun _ _ => mem_univ _), sum_const, smul_eq_mul, card_univ, card_univ] at h1
  exact lt_irrefl _ h1

/-- **The most frequent class.** Every element of `S` has an event of one of the classes `K`, with a
parameter in `T`. If for every class the events of different elements have weights that multiply,
each `δ ^ |K|`, then the elements of `S` together have the weight `(|K| |T| δ) ^ |S|`. -/
theorem cov_classes {L V σ K T : Type*} [Zero V] [Fintype K] [Nonempty K] [Fintype T] {q δ : ℝ≥0∞}
    {A : K → T → σ → Set (L → V)} (hδ : δ ≤ 1)
    (h : ∀ c (t : σ → T) (S : Finset σ), Cov q {F | ∀ s ∈ S, F ∈ A c (t s) s}
      ((δ ^ Fintype.card K) ^ #S)) (S : Finset σ) :
    Cov q {F | ∀ s ∈ S, ∃ c t, F ∈ A c t s}
      (((Fintype.card K * Fintype.card T : ℕ) * δ) ^ #S) := by
  classical
  have h1 : ∀ f : S → K × T, Cov q {F | ∀ s : S, F ∈ A (f s).1 (f s).2 s} (δ ^ #S) := fun f => by
    obtain ⟨c, hc⟩ := exists_card_le_card_mul_fiber fun s : S => (f s).1
    rw [Fintype.card_coe] at hc
    rcases isEmpty_or_nonempty T with hT | ⟨⟨t₀⟩⟩
    · rcases S.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
      · rw [card_empty, pow_zero]
        exact Cov.one
      · exact hT.elim (f ⟨s, hs⟩).2
    refine (h c (fun s => if hs : s ∈ S then (f ⟨s, hs⟩).2 else t₀)
      (({s | (f s).1 = c} : Finset S).map (Function.Embedding.subtype _))).mono
        (fun F hF s hs => ?_) ?_
    · obtain ⟨⟨s, hs'⟩, h2, rfl⟩ := mem_map.mp hs
      have h3 := hF ⟨s, hs'⟩
      rw [(mem_filter.mp h2).2] at h3
      change F ∈ A c (if hs : s ∈ S then (f ⟨s, hs⟩).2 else t₀) s
      rwa [dite_eq_left hs']
    · rw [card_map, ← pow_mul]
      exact pow_le_pow_right_of_le_one' hδ hc
  refine Dom.mono (Dom.iUnion h1) (fun F hF => ?_) (le_of_eq ?_)
  · choose c t hF using hF
    exact Set.mem_iUnion.mpr ⟨fun s => (c s s.property, t s s.property), fun s =>
      hF s s.property⟩
  · rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_coe, nsmul_eq_mul]
    push_cast
    ring

end WeightedCover

namespace FibonacciScheme

/-! ### Bell pairs without accepted attempt -/

/-- **The errors of the chosen Bell pair, and none if it is not accepted.** -/
theorem Good.hat {j M : ℕ} {L : Type} {q ρ γ : ℝ≥0∞} {x : Bool → ℕ → ℝ≥0∞}
    {acc : (L → Fault) → Bool} {n : (L → Fault) → Bool → Bool → Noise j} (h : Good q x ρ acc n)
    (hγ1 : 1 ≤ γ) (hγ : ∑ k ∈ range (M + 1), ρ ^ k ≤ γ) (m : Bool) (p : Bool → Pat j) :
    Cov q {F : Fin (M + 1) × L → Fault |
      ∀ h, (p h).Match (if acc (got acc F) = true then n (got acc F) m h else 0)}
      (∏ h, (p h).wt fun l => γ * x m l) := by
  by_cases h0 : ∀ h, (p h).Match 0
  · rw [prod_eq_one fun h _ => Pat.wt_eq_one_of_match_zero (h0 h) _]
    exact Cov.one
  · refine (h.first hγ1 hγ m p).mono (fun F hF => ?_) le_rfl
    by_cases ha : acc (got acc F) = true
    · exact ⟨ha, fun h => by simpa only [ha, ite_true] using hF h⟩
    · refine absurd (fun h => ?_) h0
      have h1 := hF h
      rwa [ite_eq_right ha] at h1

section Sources

variable {Out : Type} (D : Circuit Out) {j M : ℕ} {B : SelectCircuit (Bool × Frame j)}
  {q ρ γ : ℝ≥0∞} {x : Bool → ℕ → ℝ≥0∞} (acc : (B.L → Fault) → Bool)
  (n : (B.L → Fault) → Bool → Bool → Noise j)

/-- The errors of the chosen Bell pairs, and none for a pair without accepted attempt. -/
def hatN (F : EncL D B M → Fault) (i : D.L × Bool) (m h : Bool) : Noise j :=
  if acc (partGot (fun _ => acc) F F i) = true then n (partGot (fun _ => acc) F F i) m h else 0

/-- **The sources of errors**: the blocks, and the three locations of the tests. -/
abbrev ErrSrc : Type := Blk D.Q D.L ⊕ (D.L × Fin 3)

/-- The error of a source, in the picture `m`, with one test for every location. -/
noncomputable def errSrcN (F : EncL D B M → Fault) (m : Bool) (t : D.L → Bool) : ErrSrc D → Noise j
  | .inl u => onBlk D (fun i => hatN D acc n F i m) u
  | .inr (l, k) => leafN (leafErr D (fun y => F (Sum.inr y)) m (t l) l k)

/-- The strengths of the sources. -/
noncomputable def errSrcStr (q γ : ℝ≥0∞) (x : ℕ → ℝ≥0∞) : ErrSrc D → ℕ → ℝ≥0∞
  | .inl _ => fun l => γ * x l
  | .inr _ => leafStr q

variable {acc n}

/-- **The errors of all sources are quasi-independent.** -/
theorem cov_sources (h : Good q x ρ acc n) (hγ1 : 1 ≤ γ) (hγ : ∑ k ∈ range (M + 1), ρ ^ k ≤ γ)
    (m : Bool) (t : D.L → Bool) (p : ErrSrc D → Pat j) :
    Cov q {F : EncL D B M → Fault | ∀ s, (p s).Match (errSrcN D acc n F m t s)}
      (famWt (errSrcStr D q γ (x m)) p) := by
  by_cases h0 : ∀ u : D.Q, (p (Sum.inl (Sum.inl u))).Match 0
  swap
  · exact Cov.empty.mono (fun F hF => h0 fun u => hF (Sum.inl (Sum.inl u))) le_rfl
  have h1 := Cov.iInter_regions (V := Fault) (q := q) (L := Σ _ : D.L × Bool, Fin (M + 1) × B.L)
    (R := fun _ : D.L × Bool => Fin (M + 1) × B.L) (fun i a => ⟨i, a⟩)
    (fun i => sigma_mk_injective (β := fun _ : D.L × Bool => Fin (M + 1) × B.L))
    (fun _ _ _ _ h => congrArg Sigma.fst h)
    (fun i => h.hat (M := M) hγ1 hγ m fun h => p (Sum.inl (Sum.inr (i, h))))
  have h2 := cov_leaves (V := Fault) (J := D.L × Fin 3) (j := j) q
    (fun s => (s.2, (s.1.1, leafLoc (cellAt D s.1.1).2.1 m (t s.1.1) s.1.2)))
    (fun a b hab => by
      obtain ⟨⟨l, k⟩, a⟩ := a
      obtain ⟨⟨l', k'⟩, a'⟩ := b
      simp only [Prod.mk.injEq] at hab
      obtain ⟨rfl, rfl, hk⟩ := hab
      rw [leafLoc_injective _ _ _ hk])
    (fun s f => leafBit (cellAt D s.1).2.1 m (t s.1) s.2 (pic m f))
    (fun s => by
      rw [show pic m (0 : Fault) = 0 from by cases m <;> rfl]
      exact leafBit_zero _ _ _ _) fun s => p (Sum.inr s)
  refine (h1.inter_sum h2).mono (fun F hF => ⟨fun i h => hF (Sum.inl (Sum.inr (i, h))),
    fun s => hF (Sum.inr s)⟩) (le_of_eq ?_)
  rw [famWt, Fintype.prod_sum_type, Fintype.prod_sum_type,
    prod_eq_one fun u _ => Pat.wt_eq_one_of_match_zero (h0 u) _, one_mul]
  exact congrArg (· * _) (Fintype.prod_prod_type fun s : (D.L × Bool) × Bool =>
    (p (Sum.inl (Sum.inr s))).wt fun l => γ * x m l).symm

/-! ### The tests -/

/-- The sources of a test: its blocks and its three locations. -/
noncomputable def testErrSrc (m : Bool) (l : D.L) (t : Bool) : Finset (ErrSrc D) :=
  (testBlk (cellAt D l) (D.basis l ^^ m) t).toFinset.disjSum ({l} ×ˢ univ)

theorem sum_testErrSrc {X : Type*} [AddCommMonoid X] (m : Bool) (l : D.L) (t : Bool)
    (f : ErrSrc D → X) :
    ∑ s ∈ testErrSrc D m l t, f s =
      ((testBlk (cellAt D l) (D.basis l ^^ m) t).map fun u => f (Sum.inl u)).sum +
        ∑ k, f (Sum.inr (l, k)) := by
  rw [testErrSrc, sum_disjSum, List.sum_toFinset _
    (nodup_testBlk _ (circCells_valid D _ (cellAt_mem D l)) _ _), sum_product, sum_singleton]

variable (acc n) in
theorem noiseAt_hatN (F : EncL D B M → Fault) (m : Bool) (t : D.L → Bool) (l : D.L) :
    noiseAt D (hatN D acc n F) (fun y => F (Sum.inr y)) m l (t l) =
      ∑ s ∈ testErrSrc D m l (t l), errSrcN D acc n F m t s := by
  rw [sum_testErrSrc]
  rfl

theorem length_testBlk_le (c : Cell D.Q D.L) (b t : Bool) : (testBlk c b t).length ≤ 3 := by
  obtain ⟨l, op, H⟩ := c
  cases op <;> cases b <;> cases t <;> simp [testBlk]

/-- The strength of the errors of a test. -/
noncomputable def testStr (q γ : ℝ≥0∞) (x : ℕ → ℝ≥0∞) (i : ℕ) : ℝ≥0∞ :=
  3 * (γ * x i) + 3 * leafStr q i

theorem sum_errSrcStr_le (x : ℕ → ℝ≥0∞) (m : Bool) (l : D.L) (t : Bool) (i : ℕ) :
    ∑ s ∈ testErrSrc D m l t, errSrcStr D q γ x s i ≤ testStr q γ x i := by
  rw [sum_testErrSrc]
  refine add_le_add ?_ (le_of_eq ?_)
  · simp only [errSrcStr, List.map_const', List.sum_replicate, nsmul_eq_mul]
    exact mul_le_mul_left (by exact_mod_cast length_testBlk_le D _ _ _) _
  · simp [errSrcStr]

theorem cellBlk_disjoint_of_ne {l l' : D.L} (h : l ≠ l') :
    ∀ u ∈ cellBlk (cellAt D l), u ∉ cellBlk (cellAt D l') := by
  have : Std.Symm fun c c' : Cell D.Q D.L => ∀ u ∈ cellBlk c, u ∉ cellBlk c' :=
    ⟨fun _ _ hc u hu hu' => hc u hu' hu⟩
  refine (circCells_disjoint D).forall (cellAt_mem D l) (cellAt_mem D l') fun he => h ?_
  rw [← cellAt_fst D l, he, cellAt_fst]

/-- Tests of different locations have different sources. -/
theorem testErrSrc_disjoint (m m' t t' : Bool) {l l' : D.L} (h : l ≠ l') :
    Disjoint (testErrSrc D m l t) (testErrSrc D m' l' t') := by
  rw [disjoint_left]
  rintro (u | ⟨l₁, k⟩) hu hu'
  · rw [testErrSrc, inl_mem_disjSum, List.mem_toFinset] at hu hu'
    exact cellBlk_disjoint_of_ne D h u (testBlk_subset _ _ _ u hu) (testBlk_subset _ _ _ u hu')
  · rw [testErrSrc, inr_mem_disjSum, mem_product, mem_singleton] at hu hu'
    exact h (hu.1.symm.trans hu'.1)

/-- **Errors of tests that are not corrected**, one test for every location of `S`, in one
picture. -/
theorem cov_tests (h : Good q x ρ acc n) (hγ1 : 1 ≤ γ) (hγ : ∑ k ∈ range (M + 1), ρ ^ k ≤ γ)
    (m : Bool) (t : D.L → Bool) (S : Finset D.L) :
    Cov q {F : EncL D B M → Fault | ∀ l ∈ S,
      (decN m (noiseAt D (hatN D acc n F) (fun y => F (Sum.inr y)) m l (t l))).2 = true}
      (((decW (testStr q γ (x m)) j).2.1 + (decW (testStr q γ (x m)) j).2.2) ^ #S) := by
  have h1 : Test1 (testStr q γ (x m)) {N : Noise j | (decN m N).2 = true}
      ((decW (testStr q γ (x m)) j).2.1 + (decW (testStr q γ (x m)) j).2.2) :=
    ((decN_test m _ j).2.1.union (decN_test m _ j).2.2).mono (fun N hN => by
      cases hf : (decN m N).1
      · exact Or.inr ⟨hf, hN⟩
      · exact Or.inl ⟨hf, hN⟩) le_rfl
  have h2 := test_inter (x := errSrcStr D q γ (x m)) (fun l : S => testErrSrc D m l (t l))
    (fun a b hab => testErrSrc_disjoint D m m _ _ fun he => hab (Subtype.ext he))
    (fun l => test_of_sum (testErrSrc D m l (t l))
      (fun i _ => sum_errSrcStr_le D (x m) m l (t l) i) h1)
    fun l N N' hN hE => by
      change (decN m (∑ i ∈ testErrSrc D m l (t l), N' i)).2 = true
      rw [← sum_congr rfl hN]
      exact hE
  refine (Dom.comap' (fun F => errSrcN D acc n F m t) (cov_sources D h hγ1 hγ m t) h2).mono
    (fun F hF l => ?_) (le_of_eq ?_)
  · have h3 := hF l l.property
    rwa [noiseAt_hatN] at h3
  · rw [prod_const, card_univ, Fintype.card_coe]

/-- **Bell pairs without accepted attempt**, different ones for the locations of `S`. -/
theorem cov_exhausted (h : Good q x ρ acc n) (i : D.L → D.L × Bool) {S : Finset D.L}
    (hi : Set.InjOn i S) : Cov q {F : EncL D B M → Fault | ∀ l ∈ S,
      acc (partGot (fun _ => acc) F F (i l)) = false} ((ρ ^ (M + 1)) ^ #S) := by
  refine (Cov.iInter_regions (V := Fault) (q := q) (L := EncL D B M) (ι := S)
    (R := fun _ => Fin (M + 1) × B.L) (fun l a => Sum.inl ⟨i l, a⟩)
    (fun l => Sum.inl_injective.comp (sigma_mk_injective
      (β := fun _ : D.L × Bool => Fin (M + 1) × B.L)))
    (fun l l' a b hab => Subtype.ext (hi l.property l'.property
      (congrArg Sigma.fst (Sum.inl.inj hab))))
    fun _ => cov_exhaust (M := M) h.2).mono (fun F hF l => hF l l.property) (le_of_eq ?_)
  rw [prod_const, card_univ, Fintype.card_coe]

/-! ### The four classes -/

variable (acc n) in
/-- **The four classes of causes of a fault** of the location `l` of `D`, two events in each:
an error of a test in one of the two pictures, an own Bell pair without accepted attempt, and a Bell
pair without accepted attempt that holds a qubit of the location. -/
def causeAt : Bool × Bool → Bool → D.L → Set (EncL D B M → Fault)
  | (false, m), t, l =>
    {F | (decN m (noiseAt D (hatN D acc n F) (fun y => F (Sum.inr y)) m l t)).2 = true}
  | (true, false), p, l => {F | acc (partGot (fun _ => acc) F F (l, p)) = false}
  | (true, true), p, l => {F | ∃ u ∈ (cellAt D l).2.1.supp, port (cellAt D l).2.1 u = p ∧
      ∃ i h, (cellAt D l).2.2 u = Sum.inr (i, h) ∧ acc (partGot (fun _ => acc) F F i) = false}

/-- **A location of `D` with a fault has one of the causes.** -/
theorem exists_causeAt {F : EncL D B M → Fault} {l : D.L}
    (h : trackF D (errAt D (fun i => n (partGot (fun _ => acc) F F i))
      fun y => F (Sum.inr y)) l ≠ 0) : ∃ c p, F ∈ causeAt D acc n c p l := by
  obtain ⟨m, t, hmt⟩ := exists_of_trackF_ne_zero D h
  rw [errAt] at hmt
  split_ifs at hmt
  by_cases ha : ∀ u ∈ testBlk (cellAt D l) (D.basis l ^^ m) t, ∀ i h, u = Sum.inr (i, h) →
      acc (partGot (fun _ => acc) F F i) = true
  · refine ⟨(false, m), t, ?_⟩
    change (decN m (noiseAt D (hatN D acc n F) (fun y => F (Sum.inr y)) m l t)).2 = true
    rw [← hmt, noiseAt, noiseAt]
    refine congrArg (fun N : Noise j => (decN m (N + _)).2) (congrArg List.sum
      (List.map_congr_left fun u hu => ?_))
    rcases u with u | ⟨i, h⟩
    · rfl
    · exact ite_eq_left (ha _ hu i h rfl)
  · push Not at ha
    obtain ⟨u, hu, i, h, rfl, hi⟩ := ha
    have hi' : acc (partGot (fun _ => acc) F F i) = false := by simpa using hi
    have h1 := testBlk_subset _ _ _ _ hu
    rw [cellBlk, List.mem_append, List.mem_map, cellAt_fst, List.mem_cons,
      List.mem_singleton] at h1
    rcases h1 with ⟨u, hu, he⟩ | he | he
    · exact ⟨(true, true), _, u, hu, rfl, i, h, he, hi'⟩
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Sum.inr.inj he)
      exact ⟨(true, false), false, hi'⟩
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Sum.inr.inj he)
      exact ⟨(true, false), true, hi'⟩

/-- **Events of one class for the locations of `S`** have weights that multiply. -/
theorem cov_causeAt {δ : ℝ≥0∞} (h : Good q x ρ acc n) (hγ1 : 1 ≤ γ)
    (hγ : ∑ k ∈ range (M + 1), ρ ^ k ≤ γ)
    (hx : ∀ m, (decW (testStr q γ (x m)) j).2.1 + (decW (testStr q γ (x m)) j).2.2 ≤ δ)
    (hρ : ρ ^ (M + 1) ≤ δ) (c : Bool × Bool) (t : D.L → Bool) (S : Finset D.L) :
    Cov q {F : EncL D B M → Fault | ∀ l ∈ S, F ∈ causeAt D acc n c (t l) l} (δ ^ #S) := by
  rcases c with ⟨_ | _, m⟩
  · exact (cov_tests D h hγ1 hγ m t S).mono (fun F hF => hF) (pow_le_pow_left' (hx m) _)
  cases m
  · exact (cov_exhausted D h (fun l => (l, t l)) (S := S) fun l _ l' _ he =>
      congrArg Prod.fst he).mono (fun F hF => hF) (pow_le_pow_left' hρ _)
  · by_cases hS : ∀ l ∈ S, ∃ i : D.L × Bool, ∃ u ∈ (cellAt D l).2.1.supp,
        port (cellAt D l).2.1 u = t l ∧ ∃ h, (cellAt D l).2.2 u = Sum.inr (i, h)
    swap
    · refine Cov.empty.mono (fun F hF => hS fun l hl => ?_) le_rfl
      obtain ⟨u, hu, hp, i, h, he, -⟩ := hF l hl
      exact ⟨i, u, hu, hp, h, he⟩
    choose! i u hu hp h' he using hS
    have hh : ∀ l ∈ S, h' l = true := fun l hl =>
      ((circCells_valid D _ (cellAt_mem D l)).2 _ _ _ _ (he l hl)).1
    refine (cov_exhausted D h i (S := S) fun l hl l' hl' hi => ?_).mono (fun F hF l hl => ?_)
      (pow_le_pow_left' hρ _)
    · by_contra hne
      refine cellBlk_disjoint_of_ne D hne _
        (List.mem_append_left _ (List.mem_map_of_mem (hu l hl))) ?_
      rw [he l hl, hi, hh l hl, ← hh l' hl', ← he l' hl']
      exact List.mem_append_left _ (List.mem_map_of_mem (hu l' hl'))
    · obtain ⟨u', hu', hp', i', h1, he', ha⟩ := hF l hl
      obtain rfl := port_inj hu' (hu l hl) (hp'.trans (hp l hl).symm)
      rw [he l hl] at he'
      rwa [← (Prod.mk.inj (Sum.inr.inj he')).1] at ha

/-- **The noise of the simulated circuit**: the locations of `D` with a fault are locally
stochastic. -/
theorem cov_track {δ : ℝ≥0∞} (h : Good q x ρ acc n) (hγ1 : 1 ≤ γ)
    (hγ : ∑ k ∈ range (M + 1), ρ ^ k ≤ γ)
    (hx : ∀ m, (decW (testStr q γ (x m)) j).2.1 + (decW (testStr q γ (x m)) j).2.2 ≤ δ ^ 4)
    (hρ : ρ ^ (M + 1) ≤ δ ^ 4) (hδ : δ ≤ 1) (S : Finset D.L) :
    Cov q {F : EncL D B M → Fault | ∀ l ∈ S, trackF D (errAt D
      (fun i => n (partGot (fun _ => acc) F F i)) fun y => F (Sum.inr y)) l ≠ 0}
        ((8 * δ) ^ #S) := by
  refine (cov_classes (K := Bool × Bool) (T := Bool) hδ (fun c t S => ?_) S).mono
    (fun F hF l hl => exists_causeAt D (hF l hl)) ?_
  · exact cov_causeAt D h hγ1 hγ hx hρ c t S
  · norm_num [Fintype.card_prod]

end Sources

end FibonacciScheme
