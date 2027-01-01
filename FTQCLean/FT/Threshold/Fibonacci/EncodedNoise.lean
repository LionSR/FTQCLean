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
(`WeightedCover.dom_classes`).

## Main statements

* `WeightedCover.dom_classes`: the choice of the most frequent class.
* `FibonacciScheme.dom_track`: the simulated noise, for any circuit that records the tests.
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
theorem dom_classes {Ω β σ K T : Type*} {B : β → Set Ω} {w : β → ℝ≥0∞} [Fintype K] [Nonempty K]
    [Fintype T] [Nonempty T] {δ : ℝ≥0∞} {A : K → T → σ → Set Ω} (hδ : δ ≤ 1)
    (h : ∀ c (t : σ → T) (S : Finset σ), Dom B w {ω | ∀ s ∈ S, ω ∈ A c (t s) s}
      ((δ ^ Fintype.card K) ^ #S)) (S : Finset σ) :
    Dom B w {ω | ∀ s ∈ S, ∃ c t, ω ∈ A c t s}
      (((Fintype.card K * Fintype.card T : ℕ) * δ) ^ #S) := by
  classical
  have h1 : ∀ f : S → K × T, Dom B w {ω | ∀ s : S, ω ∈ A (f s).1 (f s).2 s} (δ ^ #S) := fun f => by
    obtain ⟨c, hc⟩ := exists_card_le_card_mul_fiber fun s : S => (f s).1
    rw [Fintype.card_coe] at hc
    refine (h c (fun s => if hs : s ∈ S then (f ⟨s, hs⟩).2 else Classical.arbitrary T)
      (({s | (f s).1 = c} : Finset S).map (Function.Embedding.subtype _))).mono
        (fun ω hω s hs => ?_) ?_
    · obtain ⟨⟨s, hs'⟩, h2, rfl⟩ := mem_map.mp hs
      have h3 := hω ⟨s, hs'⟩
      rw [(mem_filter.mp h2).2] at h3
      change ω ∈ A c (if hs : s ∈ S then (f ⟨s, hs⟩).2 else Classical.arbitrary T) s
      rwa [dite_eq_left hs']
    · rw [card_map, ← pow_mul]
      exact pow_le_pow_right_of_le_one' hδ hc
  refine Dom.mono (Dom.iUnion h1) (fun ω hω => ?_) (le_of_eq ?_)
  · choose c t hω using hω
    exact Set.mem_iUnion.mpr ⟨fun s => (c s s.property, t s s.property), fun s =>
      hω s s.property⟩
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

/-! ### The sources of errors -/

section Sources

variable {Out : Type} (D : Circuit Out) {j : ℕ} {Ω κ : Type} (ok : Ω → D.L × Bool → Bool)
  (N : Ω → D.L × Bool → Bool → Bool → Noise j) (V : Ω → Bool → D.L → Bool → κ → Noise j)

/-- The errors of the chosen Bell pairs, and none for a pair without accepted attempt. -/
def hatN (ω : Ω) (i : D.L × Bool) (m h : Bool) : Noise j := if ok ω i = true then N ω i m h else 0

variable (κ) in
/-- **The sources of errors**: the blocks, and the errors `κ` made at the tests. -/
abbrev ErrSrc : Type := Blk D.Q D.L ⊕ (D.L × κ)

/-- The error of a source, in the picture `m`, with one test for every location. -/
def errSrcN (ω : Ω) (m : Bool) (t : D.L → Bool) : ErrSrc D κ → Noise j
  | .inl u => onBlk D (fun i => hatN D ok N ω i m) u
  | .inr (l, k) => V ω m l (t l) k

/-- The strengths of the sources: `z` for the blocks, `v` for the errors made at the tests. -/
def errSrcStr (z : ℕ → ℝ≥0∞) (v : κ → ℕ → ℝ≥0∞) : ErrSrc D κ → ℕ → ℝ≥0∞
  | .inl _ => z
  | .inr s => v s.2

/-! ### The tests -/

variable [Fintype κ]

/-- The sources of a test: its blocks and the errors made at it. -/
noncomputable def testErrSrc (m : Bool) (l : D.L) (t : Bool) : Finset (ErrSrc D κ) :=
  (testBlk (cellAt D l) (D.basis l ^^ m) t).toFinset.disjSum ({l} ×ˢ univ)

theorem sum_testErrSrc {X : Type*} [AddCommMonoid X] (m : Bool) (l : D.L) (t : Bool)
    (f : ErrSrc D κ → X) :
    ∑ s ∈ testErrSrc D m l t, f s =
      ((testBlk (cellAt D l) (D.basis l ^^ m) t).map fun u => f (Sum.inl u)).sum +
        ∑ k, f (Sum.inr (l, k)) := by
  rw [testErrSrc, sum_disjSum, List.sum_toFinset _
    (nodup_testBlk _ (circCells_valid D _ (cellAt_mem D l)) _ _), sum_product, sum_singleton]

theorem noiseAt_hatN (ω : Ω) (m : Bool) (t : D.L → Bool) (l : D.L) :
    noiseAt D (hatN D ok N ω) (fun m l t => ∑ k, V ω m l t k) m l (t l) =
      ∑ s ∈ testErrSrc D m l (t l), errSrcN D ok N V ω m t s := by
  rw [sum_testErrSrc]
  rfl

theorem length_testBlk_le (c : Cell D.Q D.L) (b t : Bool) : (testBlk c b t).length ≤ 3 := by
  obtain ⟨l, op, H⟩ := c
  cases op <;> cases b <;> cases t <;> simp [testBlk]

/-- The strength of the errors of a test. -/
noncomputable def testStr (z : ℕ → ℝ≥0∞) (v : κ → ℕ → ℝ≥0∞) (i : ℕ) : ℝ≥0∞ :=
  3 * z i + ∑ k, v k i

theorem sum_errSrcStr_le (z : ℕ → ℝ≥0∞) (v : κ → ℕ → ℝ≥0∞) (m : Bool) (l : D.L) (t : Bool)
    (i : ℕ) : ∑ s ∈ testErrSrc D m l t, errSrcStr D z v s i ≤ testStr z v i := by
  rw [sum_testErrSrc]
  refine add_le_add ?_ le_rfl
  simp only [errSrcStr, List.map_const', List.sum_replicate, nsmul_eq_mul]
  exact mul_le_mul_left (by exact_mod_cast length_testBlk_le D _ _ _) _

theorem cellBlk_disjoint_of_ne {l l' : D.L} (h : l ≠ l') :
    ∀ u ∈ cellBlk (cellAt D l), u ∉ cellBlk (cellAt D l') := by
  have : Std.Symm fun c c' : Cell D.Q D.L => ∀ u ∈ cellBlk c, u ∉ cellBlk c' :=
    ⟨fun _ _ hc u hu hu' => hc u hu' hu⟩
  refine (circCells_disjoint D).forall (cellAt_mem D l) (cellAt_mem D l') fun he => h ?_
  rw [← cellAt_fst D l, he, cellAt_fst]

/-- Tests of different locations have different sources. -/
theorem testErrSrc_disjoint (m m' t t' : Bool) {l l' : D.L} (h : l ≠ l') :
    Disjoint (testErrSrc (κ := κ) D m l t) (testErrSrc D m' l' t') := by
  rw [disjoint_left]
  rintro (u | ⟨l₁, k⟩) hu hu'
  · rw [testErrSrc, inl_mem_disjSum, List.mem_toFinset] at hu hu'
    exact cellBlk_disjoint_of_ne D h u (testBlk_subset _ _ _ u hu) (testBlk_subset _ _ _ u hu')
  · rw [testErrSrc, inr_mem_disjSum, mem_product, mem_singleton] at hu hu'
    exact h (hu.1.symm.trans hu'.1)

section Weights

variable {β : Type*} {B : β → Set Ω} {w : β → ℝ≥0∞} {ok N V} {z : Bool → ℕ → ℝ≥0∞}
  {v : Bool → κ → ℕ → ℝ≥0∞} (hs : ∀ m t (p : ErrSrc D κ → Pat j),
    Dom B w {ω | ∀ s, (p s).Match (errSrcN D ok N V ω m t s)} (famWt (errSrcStr D (z m) (v m)) p))

include hs in
/-- **Errors of tests that are not corrected**, one test for every location of `S`, in one
picture. -/
theorem dom_tests (m : Bool) (t : D.L → Bool) (S : Finset D.L) :
    Dom B w {ω | ∀ l ∈ S,
      (decN m (noiseAt D (hatN D ok N ω) (fun m l t => ∑ k, V ω m l t k) m l (t l))).2 = true}
      (((decW (testStr (z m) (v m)) j).2.1 + (decW (testStr (z m) (v m)) j).2.2) ^ #S) := by
  classical
  have h1 : Test1 (testStr (z m) (v m)) {N : Noise j | (decN m N).2 = true}
      ((decW (testStr (z m) (v m)) j).2.1 + (decW (testStr (z m) (v m)) j).2.2) :=
    ((decN_test m _ j).2.1.union (decN_test m _ j).2.2).mono (fun N hN => by
      cases hf : (decN m N).1
      · exact Or.inr ⟨hf, hN⟩
      · exact Or.inl ⟨hf, hN⟩) le_rfl
  have h2 := test_inter (x := errSrcStr D (z m) (v m)) (fun l : S => testErrSrc D m l (t l))
    (fun a b hab => testErrSrc_disjoint D m m _ _ fun he => hab (Subtype.ext he))
    (fun l => test_of_sum (testErrSrc D m l (t l))
      (fun i _ => sum_errSrcStr_le D (z m) (v m) m l (t l) i) h1)
    fun l N N' hN hE => by
      change (decN m (∑ i ∈ testErrSrc D m l (t l), N' i)).2 = true
      rw [← sum_congr rfl hN]
      exact hE
  refine (Dom.comap' (fun ω => errSrcN D ok N V ω m t) (hs m t) h2).mono
    (fun ω hω l => ?_) (le_of_eq ?_)
  · have h3 := hω l l.property
    rwa [noiseAt_hatN] at h3
  · rw [prod_const, card_univ, Fintype.card_coe]

end Weights

/-! ### The four classes -/

/-- **The four classes of causes of a fault** of the location `l` of `D`, two events in each:
an error of a test in one of the two pictures, an own Bell pair without accepted attempt, and a Bell
pair without accepted attempt that holds a qubit of the location. -/
def causeAt : Bool × Bool → Bool → D.L → Set Ω
  | (false, m), t, l => {ω | (decN m (noiseAt D (hatN D ok N ω) (fun m l t => ∑ k, V ω m l t k)
      m l t)).2 = true}
  | (true, false), p, l => {ω | ok ω (l, p) = false}
  | (true, true), p, l => {ω | ∃ u ∈ (cellAt D l).2.1.supp, port (cellAt D l).2.1 u = p ∧
      ∃ i h, (cellAt D l).2.2 u = Sum.inr (i, h) ∧ ok ω i = false}

variable {ok N V} {V' : Ω → Bool → D.L → Bool → Noise j}
  (hV : ∀ ω m l t, (∀ i h, Sum.inr (i, h) ∈ testBlk (cellAt D l) (D.basis l ^^ m) t →
    ok ω i = true) → V' ω m l t = ∑ k, V ω m l t k)

include hV in
/-- **A location of `D` with a fault has one of the causes.** The errors `V'` made at a test are the
sums of the errors `V`, if the Bell pairs at the test have accepted attempts. -/
theorem exists_causeAt {ω : Ω} {l : D.L} (h : trackF D (errAt D (N ω) (V' ω)) l ≠ 0) :
    ∃ c p, ω ∈ causeAt D ok N V c p l := by
  obtain ⟨m, t, hmt⟩ := exists_of_trackF_ne_zero D h
  rw [errAt] at hmt
  split_ifs at hmt
  by_cases ha : ∀ u ∈ testBlk (cellAt D l) (D.basis l ^^ m) t, ∀ i h, u = Sum.inr (i, h) →
      ok ω i = true
  · refine ⟨(false, m), t, ?_⟩
    change (decN m (noiseAt D (hatN D ok N ω) (fun m l t => ∑ k, V ω m l t k) m l t)).2 = true
    rw [← hmt, noiseAt, noiseAt, hV ω m l t fun i h hu => ha _ hu i h rfl]
    refine congrArg (fun N : Noise j => (decN m (N + _)).2) (congrArg List.sum
      (List.map_congr_left fun u hu => ?_))
    rcases u with u | ⟨i, h⟩
    · rfl
    · exact ite_eq_left (ha _ hu i h rfl)
  · push Not at ha
    obtain ⟨u, hu, i, h, rfl, hi⟩ := ha
    have hi' : ok ω i = false := by simpa using hi
    have h1 := testBlk_subset _ _ _ _ hu
    rw [cellBlk, List.mem_append, List.mem_map, cellAt_fst, List.mem_cons,
      List.mem_singleton] at h1
    rcases h1 with ⟨u, hu, he⟩ | he | he
    · exact ⟨(true, true), _, u, hu, rfl, i, h, he, hi'⟩
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Sum.inr.inj he)
      exact ⟨(true, false), false, hi'⟩
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Sum.inr.inj he)
      exact ⟨(true, false), true, hi'⟩

section Weights

variable {β : Type*} {B : β → Set Ω} {w : β → ℝ≥0∞} {z : Bool → ℕ → ℝ≥0∞}
  {v : Bool → κ → ℕ → ℝ≥0∞} {δ r : ℝ≥0∞} (hs : ∀ m t (p : ErrSrc D κ → Pat j),
    Dom B w {ω | ∀ s, (p s).Match (errSrcN D ok N V ω m t s)} (famWt (errSrcStr D (z m) (v m)) p))
  (he : ∀ (i : D.L → D.L × Bool) (S : Finset D.L), Set.InjOn i S →
    Dom B w {ω | ∀ l ∈ S, ok ω (i l) = false} (r ^ #S))

include hs he in
/-- **Events of one class for the locations of `S`** have weights that multiply. -/
theorem dom_causeAt
    (hx : ∀ m, (decW (testStr (z m) (v m)) j).2.1 + (decW (testStr (z m) (v m)) j).2.2 ≤ δ)
    (hr : r ≤ δ) (c : Bool × Bool) (t : D.L → Bool) (S : Finset D.L) :
    Dom B w {ω | ∀ l ∈ S, ω ∈ causeAt D ok N V c (t l) l} (δ ^ #S) := by
  rcases c with ⟨_ | _, m⟩
  · exact (dom_tests D hs m t S).mono (fun ω hω => hω) (pow_le_pow_left' (hx m) _)
  cases m
  · exact (he (fun l => (l, t l)) S fun l _ l' _ he =>
      congrArg Prod.fst he).mono (fun ω hω => hω) (pow_le_pow_left' hr _)
  · by_cases hS : ∀ l ∈ S, ∃ i : D.L × Bool, ∃ u ∈ (cellAt D l).2.1.supp,
        port (cellAt D l).2.1 u = t l ∧ ∃ h, (cellAt D l).2.2 u = Sum.inr (i, h)
    swap
    · refine Dom.empty.mono (fun ω hω => hS fun l hl => ?_) le_rfl
      obtain ⟨u, hu, hp, i, h, he, -⟩ := hω l hl
      exact ⟨i, u, hu, hp, h, he⟩
    choose! i u hu hp h' hi using hS
    have hh : ∀ l ∈ S, h' l = true := fun l hl =>
      ((circCells_valid D _ (cellAt_mem D l)).2 _ _ _ _ (hi l hl)).1
    refine (he i S fun l hl l' hl' hii => ?_).mono (fun ω hω l hl => ?_) (pow_le_pow_left' hr _)
    · by_contra hne
      refine cellBlk_disjoint_of_ne D hne _
        (List.mem_append_left _ (List.mem_map_of_mem (hu l hl))) ?_
      rw [hi l hl, hii, hh l hl, ← hh l' hl', ← hi l' hl']
      exact List.mem_append_left _ (List.mem_map_of_mem (hu l' hl'))
    · obtain ⟨u', hu', hp', i', h1, he', ha⟩ := hω l hl
      obtain rfl := port_inj hu' (hu l hl) (hp'.trans (hp l hl).symm)
      rw [hi l hl] at he'
      rwa [← (Prod.mk.inj (Sum.inr.inj he')).1] at ha

include hV hs he in
/-- **The noise of the simulated circuit**: the locations of `D` with a fault are locally
stochastic, if the errors of the sources are quasi-independent and the exhausted Bell pairs are
locally stochastic. -/
theorem dom_track
    (hx : ∀ m, (decW (testStr (z m) (v m)) j).2.1 + (decW (testStr (z m) (v m)) j).2.2 ≤ δ ^ 4)
    (hr : r ≤ δ ^ 4) (hδ : δ ≤ 1) (S : Finset D.L) :
    Dom B w {ω | ∀ l ∈ S, trackF D (errAt D (N ω) (V' ω)) l ≠ 0}
      ((8 * δ) ^ #S) := by
  refine (dom_classes (K := Bool × Bool) (T := Bool) hδ (fun c t S => ?_) S).mono
    (fun ω hω l hl => exists_causeAt D hV (hω l hl)) ?_
  · exact dom_causeAt D hs he hx hr c t S
  · norm_num [Fintype.card_prod]

end Weights

end Sources

/-! ### The noise of the encoded circuit -/

section Encode

variable {Out : Type} (D : Circuit Out) {j M : ℕ} {B : SelectCircuit (Bool × Frame j)}
  {q ρ γ : ℝ≥0∞} {x : Bool → ℕ → ℝ≥0∞} {acc : (B.L → Fault) → Bool}
  {n : (B.L → Fault) → Bool → Bool → Noise j}

/-- **The errors of all sources are quasi-independent.** -/
theorem cov_sources (h : Good q x ρ acc n) (hγ1 : 1 ≤ γ) (hγ : ∑ k ∈ range (M + 1), ρ ^ k ≤ γ)
    (m : Bool) (t : D.L → Bool) (p : ErrSrc D (Fin 3) → Pat j) :
    Cov q {F : EncL D B M → Fault | ∀ s, (p s).Match (errSrcN D
      (fun F i => acc (partGot (fun _ => acc) F F i)) (fun F i => n (partGot (fun _ => acc) F F i))
        (fun F m l t k => leafN (leafErr D (fun y => F (Sum.inr y)) m t l k)) F m t s)}
      (famWt (errSrcStr D (fun l => γ * x m l) fun _ => leafStr q) p) := by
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

/-- **Bell pairs without accepted attempt**, different ones for the locations of `S`. -/
theorem cov_exhausted (h : Good q x ρ acc n) (i : D.L → D.L × Bool) (S : Finset D.L)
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

/-- **The noise of the circuit simulated by the encoded circuit** is locally stochastic. -/
theorem cov_track {δ : ℝ≥0∞} (h : Good q x ρ acc n) (hγ1 : 1 ≤ γ)
    (hγ : ∑ k ∈ range (M + 1), ρ ^ k ≤ γ)
    (hx : ∀ m, (decW (testStr (fun l => γ * x m l) fun _ : Fin 3 => leafStr q) j).2.1 +
      (decW (testStr (fun l => γ * x m l) fun _ : Fin 3 => leafStr q) j).2.2 ≤ δ ^ 4)
    (hρ : ρ ^ (M + 1) ≤ δ ^ 4) (hδ : δ ≤ 1) (S : Finset D.L) :
    Cov q {F : EncL D B M → Fault | ∀ l ∈ S, trackF D (errAt D
      (fun i => n (partGot (fun _ => acc) F F i)) (testLeaf D fun y => F (Sum.inr y))) l ≠ 0}
        ((8 * δ) ^ #S) :=
  dom_track D (fun _ _ _ _ _ => rfl) (fun m t p => cov_sources D h hγ1 hγ m t p)
    (cov_exhausted D h) hx hρ hδ S

end Encode

end FibonacciScheme
