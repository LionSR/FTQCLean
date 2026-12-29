/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.KrausMasks
import FTQCLean.FT.Decoding.SyndromeRuntime

/-!
# A randomized Pauli representative for a coherent syndrome law

Given the outcome, draw a label string in the corresponding fiber, with weight
`x^|support|`. This is a synthetic distribution. It does not require sampling
from the physical channel, or implementing a sampler in the decoder.

To bound the probability of a set `R` of reported faults, expose just the
components meeting `R` in the union of the proposed representative and **one**
physical path. Cauchy–Schwarz uses the conditional prior mass in each cell.
Exchanging the labels inside the exposed components then cancels this mass,
including its dependence on all the unobserved qubits.
-/

open Finset SimpleGraph

namespace SyndromeTransfer

namespace Gibbs

variable {I W S : Type} [Fintype I]

/-- Squared norm after coherent summation on `D`. The coordinate `i` can include
environment indices as well as the computational basis. -/
noncomputable def mass (A : W → I → ℂ) (D : Finset W) : ℝ :=
  ∑ i, ‖∑ u ∈ D, A u i‖ ^ 2

theorem mass_nonneg (A : W → I → ℂ) (D : Finset W) : 0 ≤ mass A D :=
  sum_nonneg fun _ _ => sq_nonneg _

/-- Total squared norm per unit of prior mass. It vanishes on empty cells. -/
noncomputable def score (A : W → I → ℂ) (w : W → ℝ) (D : Finset W) : ℝ :=
  mass A D / ∑ u ∈ D, w u

theorem score_nonneg {w : W → ℝ} (hw : ∀ u, 0 < w u) (A : W → I → ℂ) (D : Finset W) :
    0 ≤ score A w D :=
  div_nonneg (mass_nonneg _ _) (sum_nonneg fun u _ => (hw u).le)

theorem sum_mul_score {w : W → ℝ} (hw : ∀ u, 0 < w u) (A : W → I → ℂ) (D : Finset W) :
    (∑ u ∈ D, w u) * score A w D = mass A D := by
  rcases D.eq_empty_or_nonempty with h | h
  · simp [h, mass]
  · exact mul_div_cancel₀ _ (sum_pos (fun u _ => hw u) h).ne'

/-- Refining any partition can only increase the sum of the scores. This
weighted Cauchy–Schwarz estimate also covers empty cells. -/
theorem score_partition {T : Type} (A : W → I → ℂ) {w : W → ℝ} (hw : ∀ u, 0 < w u)
    (D : Finset W) (B : Finset T) (cell : T → Finset W)
    (hc : ∀ t ∈ B, cell t ⊆ D)
    (hp : ∀ u ∈ D, ∃! t, t ∈ B ∧ u ∈ cell t) :
    score A w D ≤ ∑ t ∈ B, score A w (cell t) := by
  classical
  have partition {M : Type} [AddCommMonoid M] (f : W → M) :
      ∑ u ∈ D, f u = ∑ t ∈ B, ∑ u ∈ cell t, f u := by
    have he (t) (ht : t ∈ B) : cell t = D.filter (· ∈ cell t) := by
      ext u
      exact ⟨fun h => mem_filter.mpr ⟨hc t ht h, h⟩, fun h => (mem_filter.mp h).2⟩
    rw [sum_congr (s₂ := B) rfl (fun t ht => congrArg (fun s => ∑ u ∈ s, f u) (he t ht))]
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun u hu => ?_
    obtain ⟨t, ⟨ht, h⟩, hun⟩ := hp u hu
    rw [sum_eq_single_of_mem t ht, ite_eq_left h]
    exact fun a ha hne => ite_eq_right (fun h' => hne (hun a ⟨ha, h'⟩))
  unfold score mass
  rw [partition w, sum_div]
  conv_rhs => enter [2, t]; rw [sum_div]
  rw [sum_comm (s := B)]
  refine sum_le_sum fun i _ => ?_
  rw [partition (fun u => A u i)]
  let b := fun t => ∑ u ∈ cell t, w u
  have hb (t) : 0 ≤ b t := sum_nonneg fun _ _ => (hw _).le
  refine div_le_of_le_mul₀ (sum_nonneg fun t _ => hb t)
    (sum_nonneg fun t _ => div_nonneg (sq_nonneg _) (hb t)) ?_
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans
    (sum_sq_le_sum_mul_sum_of_sq_le_mul _
      (fun t _ => div_nonneg (sq_nonneg _) (hb t)) (fun t _ => hb t) ?_)
  intro t _
  rcases (cell t).eq_empty_or_nonempty with h | h
  · simp [h]
  · exact (div_mul_cancel₀ _ (sum_pos (fun _ _ => hw _) h).ne').ge

variable [Fintype W] [DecidableEq S]

/-- The synthetic distribution. Conditional on the measured outcome, use the
prior `w` restricted to that fiber. -/
noncomputable def law (σ : W → S) (A : W → I → ℂ) (w : W → ℝ) (e : W) : ℝ :=
  w e * score A w (univ.filter (fun u => σ u = σ e))

theorem sum_law {w : W → ℝ} (hw : ∀ e, 0 < w e) (σ : W → S) (A : W → I → ℂ) (s : S) :
    ∑ e with σ e = s, law σ A w e = mass A (univ.filter fun e => σ e = s) := by
  rw [← sum_mul_score hw, sum_mul]
  exact sum_congr rfl fun e he => by rw [law, (mem_filter.mp he).2]

theorem law_nonneg {w : W → ℝ} (hw : ∀ e, 0 < w e) (σ : W → S) (A : W → I → ℂ) (e : W) :
    0 ≤ law σ A w e :=
  mul_nonneg (hw e).le (score_nonneg hw _ _)

variable {V Y : Type} [Fintype V] [DecidableEq V] [Fintype Y] [DecidableEq Y] [Zero Y]
  {G : SimpleGraph V} [DecidableRel G.Adj] {R K E F : Finset V} {e u : V → Y}
  {σ : (V → Y) → S} {s : S}

/-- Replace the labels of `e` inside `K` by those of `u`. -/
def splice (K : Finset V) (u e : V → Y) (v : V) : Y := if v ∈ K then u v else e v

/-- Exchange within any union of components preserves the measured outcome. -/
def Local (G : SimpleGraph V) (σ : (V → Y) → S) : Prop :=
  ∀ e u, σ e = σ u → ∀ K, G.IsComponentUnion (faults e ∪ faults u) K →
    σ (splice K u e) = σ e

/-- A cell specifies the measured outcome, the exact support on `K` and an empty
external boundary of `K`. -/
def cell (G : SimpleGraph V) [DecidableRel G.Adj] (σ : (V → Y) → S) (s : S)
    (K E : Finset V) : Finset (V → Y) :=
  univ.filter fun e => σ e = s ∧ faults e ∩ K = E ∧ Disjoint (G.outerBoundary K) (faults e)

theorem mem_cell : e ∈ cell G σ s K E ↔
    σ e = s ∧ faults e ∩ K = E ∧ Disjoint (G.outerBoundary K) (faults e) := by
  simp [cell]

theorem componentUnion (he : e ∈ cell G σ s K E) (hu : u ∈ cell G σ s K F)
    (hk : E ∪ F = K) : G.IsComponentUnion (faults e ∪ faults u) K := by
  obtain ⟨-, he', he''⟩ := mem_cell.mp he
  obtain ⟨-, hu', hu''⟩ := mem_cell.mp hu
  rw [isComponentUnion_iff, disjoint_union_right, ← inter_eq_right, union_inter_distrib_right,
    he', hu']
  exact ⟨hk, he'', hu''⟩

/-- The projected region and the two supports inside it. -/
abbrev Triple (V : Type) := Finset V × Finset V × Finset V

open scoped Classical in
noncomputable def triples (G : SimpleGraph V) (R : Finset V) : Finset (Triple V) :=
  univ.filter fun t => G.IsClusterCover R t.1 ∧ R ⊆ t.2.1 ∧ t.2.1 ∪ t.2.2 = t.1

omit [DecidableRel G.Adj] in
theorem mem_triples : (K, E, F) ∈ triples G R ↔
    G.IsClusterCover R K ∧ R ⊆ E ∧ E ∪ F = K := by
  classical
  simp [triples]

/-- For each proposal covering `R`, these cells partition the physical paths in its
fiber. This uniqueness is what lets us charge **one** physical support. -/
theorem partition (he : σ e = s) (hR : R ⊆ faults e) (hu : σ u = s) :
    ∃! t, (t ∈ triples G R ∧ e ∈ cell G σ s t.1 t.2.1) ∧
      u ∈ cell G σ s t.1 t.2.2 := by
  let Q := faults e ∪ faults u
  let X := G.reachSet Q R
  have hcover : G.IsClusterCover R X :=
    G.isClusterCover_reachSet (hR.trans subset_union_left)
  have hc : G.IsComponentUnion Q X := G.isComponentUnion_reachSet _ _
  obtain ⟨hsub, hdis⟩ := isComponentUnion_iff.mp hc
  obtain ⟨he', hu'⟩ := disjoint_union_right.mp hdis
  refine ⟨(X, faults e ∩ X, faults u ∩ X),
    ⟨⟨mem_triples.mpr ⟨hcover, subset_inter hR hcover.subset, ?_⟩,
      mem_cell.mpr ⟨he, rfl, he'⟩⟩, mem_cell.mpr ⟨hu, rfl, hu'⟩⟩, ?_⟩
  · exact (union_inter_distrib_right _ _ _).symm.trans (inter_eq_right.mpr hsub)
  · rintro ⟨K, E, F⟩ ⟨⟨hk, h₁⟩, h₂⟩
    obtain ⟨hcov, -, heq⟩ := mem_triples.mp hk
    have h : X = K := (componentUnion h₁ h₂ heq).reachSet_eq hcov
    change (K, E, F) = (X, faults e ∩ X, faults u ∩ X)
    rw [h, (mem_cell.mp h₁).2.1, (mem_cell.mp h₂).2.1]

/-- The unnormalized product prior. -/
noncomputable def prior (x : ℝ) (e : V → Y) := x ^ #(faults e)

variable {x : ℝ}

omit [DecidableEq V] [Fintype Y] in
theorem prior_pos (hx : 0 < x) (e : V → Y) : 0 < prior x e := pow_pos hx _

omit [Fintype Y] in
theorem faults_splice (K : Finset V) (u e : V → Y) :
    faults (splice K u e) ∩ K = faults u ∩ K ∧
    faults (splice K u e) \ K = faults e \ K := by
  have hf (a : V → Y) (i : V) : i ∈ faults a ↔ a i ≠ 0 := by simp [faults]
  constructor <;> ext v <;>
    simp only [mem_inter, mem_sdiff, hf, splice] <;>
    by_cases hv : v ∈ K <;> simp [hv]

theorem Local.splice_mem (hl : Local G σ) (he : e ∈ cell G σ s K E)
    (hu : u ∈ cell G σ s K F) (hk : E ∪ F = K) : splice K u e ∈ cell G σ s K F := by
  have hs := (mem_cell.mp he).1
  have hs' := hs.trans (mem_cell.mp hu).1.symm
  refine mem_cell.mpr ⟨(hl _ _ hs' _ (componentUnion he hu hk)).trans hs,
    (faults_splice _ _ _).1.trans (mem_cell.mp hu).2.1, ?_⟩
  refine disjoint_left.mpr fun v hv hv' => (disjoint_left.mp (mem_cell.mp he).2.2) hv ?_
  have hn := (mem_outerBoundary.mp hv).2
  exact mem_sdiff.mp ((faults_splice K u e).2 ▸ mem_sdiff.mpr ⟨hv', hn⟩) |>.1

theorem splice_prior (he : e ∈ cell G σ s K E) (hu : u ∈ cell G σ s K F) (x : ℝ) :
    prior x e * x ^ #F = prior x (splice K u e) * x ^ #E := by
  have h₁ := card_sdiff_add_card_inter (faults e) K
  have h₂ := card_sdiff_add_card_inter (faults (splice K u e)) K
  rw [(mem_cell.mp he).2.1] at h₁
  rw [(faults_splice K u e).1, (faults_splice K u e).2, (mem_cell.mp hu).2.1] at h₂
  rw [prior, prior, ← pow_add, ← pow_add]
  congr 1
  omega

/-- Encode the overwritten nonzero labels, keeping only the colors required
for the reconstruction. -/
def colors (e : cell G σ s K E) : E → {y : Y // y ≠ 0} := fun v =>
  ⟨e.val v, (mem_filter.mp (mem_inter.mp
    (show v.val ∈ faults e.val ∩ K by rw [(mem_cell.mp e.property).2.1]; exact v.property)).1).2⟩

theorem splice_injective (u : V → Y) :
    Function.Injective (fun e : cell G σ s K E => (splice K u e.val, colors e)) := by
  rintro a b hab
  obtain ⟨hout, hin⟩ := Prod.mk.inj hab
  refine Subtype.ext (funext fun v => ?_)
  by_cases hv : v ∈ K
  · by_cases h : v ∈ E
    · exact congrArg Subtype.val (congrFun hin ⟨v, h⟩)
    · have hz (e : cell G σ s K E) : e.val v = 0 := by
        by_contra h'
        exact h ((mem_cell.mp e.property).2.1 ▸
          mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h'⟩, hv⟩)
      exact (hz a).trans (hz b).symm
  · simpa only [splice, hv, ite_false] using congrFun hout v

/-- The ratio of two cell masses costs only the prior on the sites exchanged
and the possible colors of overwritten labels. -/
theorem Local.prior_le (hl : Local G σ) (hk : E ∪ F = K) (hu : u ∈ cell G σ s K F)
    (hx : 0 < x) :
    (∑ e ∈ cell G σ s K E, prior x e) * x ^ #F ≤
      ((Fintype.card {y : Y // y ≠ 0} : ℝ) * x) ^ #E *
        ∑ e ∈ cell G σ s K F, prior x e := by
  classical
  let B := cell G σ s K E
  let B' := cell G σ s K F
  let Z := E → {y : Y // y ≠ 0}
  let f := fun e : B => (splice K u e.val, colors e)
  have hinj : Function.Injective f := splice_injective _
  have hs : B.attach.image f ⊆ B' ×ˢ (univ : Finset Z) := by
    intro t ht
    obtain ⟨e, -, rfl⟩ := mem_image.mp ht
    exact mem_product.mpr ⟨hl.splice_mem e.property hu hk, mem_univ _⟩
  calc
    _ = ∑ t ∈ B.attach.image f, prior x t.1 * x ^ #E := by
      rw [sum_image hinj.injOn, ← sum_attach B, sum_mul]
      exact sum_congr rfl fun e _ => splice_prior e.property hu _
    _ ≤ ∑ t ∈ B' ×ˢ (univ : Finset Z), prior x t.1 * x ^ #E :=
      sum_le_sum_of_subset_of_nonneg hs fun t _ _ =>
        mul_nonneg (prior_pos hx _).le (pow_nonneg hx.le _)
    _ = _ := by
      rw [sum_product, mul_sum]
      refine sum_congr rfl fun e _ => ?_
      simp only [sum_const, card_univ, nsmul_eq_mul, Z, Fintype.card_fun, Fintype.card_coe,
        Nat.cast_pow, mul_pow]
      ring

theorem Local.cell_le (hl : Local G σ) (hk : E ∪ F = K) (hx : 0 < x)
    (A : (V → Y) → I → ℂ) (s : S) :
    (∑ e ∈ cell G σ s K E, prior x e) * score A (prior x) (cell G σ s K F) ≤
      ((Fintype.card {y : Y // y ≠ 0} : ℝ) * x) ^ #E *
        (x⁻¹ ^ #F * mass A (cell G σ s K F)) := by
  rcases (cell G σ s K F).eq_empty_or_nonempty with h | ⟨u, hu⟩
  · simp [h, score, mass]
  rw [← sum_mul_score (prior_pos hx) _ (cell G σ s K F), ← mul_assoc, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (score_nonneg (prior_pos hx) _ _)
  rw [mul_right_comm, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hx _)]
  exact hl.prior_le hk hu hx

theorem score_cover (he : σ e = s) (hR : R ⊆ faults e) (hx : 0 < x)
    (A : (V → Y) → I → ℂ) :
    score A (prior x) (univ.filter fun u => σ u = s) ≤
      ∑ t ∈ triples G R with e ∈ cell G σ s t.1 t.2.1,
        score A (prior x) (cell G σ s t.1 t.2.2) := by
  let B := (triples G R).filter (fun t => e ∈ cell G σ s t.1 t.2.1)
  refine score_partition A (prior_pos hx) (univ.filter fun u => σ u = s) B
    (fun t => cell G σ s t.1 t.2.2)
    (fun t _ u hu => mem_filter.mpr ⟨mem_univ _, (mem_cell.mp hu).1⟩) ?_
  intro u hu
  simp only [B, mem_filter]
  exact partition (G := G) he hR (mem_filter.mp hu).2

/-- The contribution of one syndrome to a support event, after swapping the
proposal with the active part of the physical path. -/
theorem Local.fiber_le (hl : Local G σ) (hx : 0 < x) (A : (V → Y) → I → ℂ)
    (R : Finset V) (s : S) :
    ∑ e with σ e = s ∧ R ⊆ faults e, law σ A (prior x) e ≤
      ∑ t ∈ triples G R, ((Fintype.card {y : Y // y ≠ 0} : ℝ) * x) ^ #t.2.1 *
        (x⁻¹ ^ #t.2.2 * mass A (cell G σ s t.1 t.2.2)) := by
  let D := univ.filter fun e => σ e = s ∧ R ⊆ faults e
  let c := fun t : Triple V => score A (prior x) (cell G σ s t.1 t.2.2)
  calc
    _ ≤ ∑ e ∈ D, ∑ t ∈ triples G R with e ∈ cell G σ s t.1 t.2.1, prior x e * c t := by
      refine sum_le_sum fun e he => ?_
      obtain ⟨hs, hR⟩ := (mem_filter.mp he).2
      rw [law, hs, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (score_cover (G := G) hs hR hx A) (prior_pos hx e).le
    _ ≤ _ := by
      conv_lhs => enter [2, e]; rw [sum_filter]
      rw [sum_comm]
      refine sum_le_sum fun t ht => ?_
      obtain ⟨K, E, F⟩ := t
      obtain ⟨-, -, hk⟩ := mem_triples.mp ht
      rw [← sum_filter, ← sum_mul]
      refine le_trans ?_ (hl.cell_le hk hx A s)
      exact mul_le_mul_of_nonneg_right
        (sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2)
          (fun e _ _ => (prior_pos hx e).le))
        (score_nonneg (prior_pos hx) _ _)

omit [Fintype V] in
/-- A weighted subset sum with mandatory sites. -/
theorem sum_mandatory (h : R ⊆ K) (a b : ℝ) :
    ∑ E ∈ K.powerset with R ⊆ E, a ^ #E * b ^ #(K \ E) =
      a ^ #R * (a + b) ^ #(K \ R) := by
  let g := fun v => if v ∈ R then (0 : ℝ) else b
  calc
    _ = ∏ v ∈ K, (a + g v) := by
      rw [prod_add (fun _ => a) g, sum_filter]
      refine sum_congr rfl fun E _ => ?_
      rw [prod_const]
      by_cases hr : R ⊆ E
      · rw [ite_eq_left hr]
        have hh : ∏ v ∈ K \ E, g v = b ^ #(K \ E) := by
          rw [← prod_const]
          exact prod_congr rfl fun _ hv => ite_eq_right (fun h' => (mem_sdiff.mp hv).2 (hr h'))
        rw [hh]
      · obtain ⟨v, hv, hn⟩ := not_subset.mp hr
        rw [ite_eq_right hr, prod_eq_zero (mem_sdiff.mpr ⟨h hv, hn⟩) (show g v = 0 by
          simp [g, hv]), mul_zero]
    _ = _ := by
      rw [← prod_sdiff h, mul_comm]
      congr 1
      · rw [← prod_const]
        exact prod_congr rfl fun v hv => by simp [g, hv]
      · rw [← prod_const]
        exact prod_congr rfl fun v hv => by simp [g, (mem_sdiff.mp hv).2]

/-- Sum the two colors of a covered region. A root must be in `E`. At every other
site at least one of `E,F` must be present. -/
theorem sum_colors (h : R ⊆ K) (a b : ℝ) :
    ∑ E : Finset V, ∑ F : Finset V,
      (if R ⊆ E ∧ E ∪ F = K then a ^ #E * b ^ #F else 0) =
        (a * (b + 1)) ^ #R * (a * (b + 1) + b) ^ #(K \ R) := by
  rw [← sum_mandatory h (a * (b + 1)) b]
  have he : (K.powerset.filter (R ⊆ ·)) = univ.filter (fun E => E ⊆ K ∧ R ⊆ E) := by
    ext E
    simp
  rw [he, sum_filter]
  refine sum_congr rfl fun E _ => ?_
  by_cases hE : E ⊆ K ∧ R ⊆ E
  · have hF : (univ.filter (fun F => R ⊆ E ∧ E ∪ F = K)) =
        K.powerset.filter (K \ E ⊆ ·) := by
      ext F
      simp only [mem_filter, mem_univ, true_and, hE.2, mem_powerset]
      constructor
      · rintro rfl
        exact ⟨subset_union_right, fun _ hv =>
          (mem_union.mp (mem_sdiff.mp hv).1).resolve_left (mem_sdiff.mp hv).2⟩
      · rintro ⟨hf, hd⟩
        exact Subset.antisymm (union_subset hE.1 hf) fun v hv => by
          by_cases he' : v ∈ E
          · exact mem_union_left _ he'
          · exact mem_union_right _ (hd (mem_sdiff.mpr ⟨hv, he'⟩))
    rw [ite_eq_left hE, ← sum_filter, hF, ← mul_sum]
    have hf := sum_mandatory (show K \ E ⊆ K from sdiff_subset) b 1
    simp only [one_pow, mul_one, Finset.sdiff_sdiff_eq_self hE.1] at hf
    rw [hf, mul_pow]
    ring
  · rw [ite_eq_right hE]
    refine sum_eq_zero fun F _ => ite_eq_right fun h' => hE ⟨?_, h'.1⟩
    rw [← h'.2]
    exact subset_union_left

open scoped Classical in
theorem sum_triples (G : SimpleGraph V) (R : Finset V) (a b : ℝ) :
    ∑ t ∈ triples G R, a ^ #t.2.1 * b ^ #t.2.2 =
      ∑ K with G.IsClusterCover R K,
        (a * (b + 1)) ^ #R * (a * (b + 1) + b) ^ #(K \ R) := by
  simp only [triples, Triple, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun K _ => ?_
  by_cases h : G.IsClusterCover R K
  · simp only [h, true_and, ite_true]
    exact sum_colors h.subset _ _
  · simp [h]

variable {Δ : ℕ} {p q a b α : ℝ}

theorem sum_triples_le (hΔ : ∀ v, #(G.neighborFinset v) ≤ Δ)
    (hp : 0 < p) (hp' : p ≤ 1) (hq : 0 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a * (b + 1) + b ≤ p * (1 - p) ^ Δ)
    (hr : a * (b + 1) ≤ q * (1 - p) ^ Δ) (R : Finset V) :
    ∑ t ∈ triples G R, a ^ #t.2.1 * b ^ #t.2.2 ≤ q ^ #R := by
  classical
  let c := p * (1 - p) ^ Δ
  have hc : 0 ≤ c := mul_nonneg hp.le (pow_nonneg (sub_nonneg.mpr hp') _)
  rw [sum_triples]
  apply le_of_mul_le_mul_left _ (pow_pos hp #R)
  rw [mul_comm (p ^ #R), mul_comm (p ^ #R), sum_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sum_pow_card_clusterCover_le hΔ hp.le hp' hc le_rfl R) (pow_nonneg hq _))
  rw [mul_sum]
  refine sum_le_sum fun K hk => ?_
  have hs := (mem_filter.mp hk).2.subset
  have hz : a * (b + 1) * p ≤ q * c := by
    unfold c
    exact (mul_le_mul_of_nonneg_right hr hp.le).trans_eq (by ring)
  calc
    _ = (a * (b + 1) * p) ^ #R * (a * (b + 1) + b) ^ #(K \ R) := by
      rw [mul_pow (a * (b + 1)) p]; ring
    _ ≤ (q * c) ^ #R * c ^ #(K \ R) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hz _)
        (pow_le_pow_left₀ (by positivity) h _) (by positivity) (by positivity)
    _ = _ := by
      rw [mul_pow, mul_assoc, ← pow_add, Nat.add_comm, card_sdiff_add_card_eq_card hs]

variable [Fintype S]

/-- **Randomized support transfer.** Conditional on the actual syndrome, the
product prior with weight `x` per nonzero label yields a locally stochastic
synthetic law. The energy assumption need only hold for the displayed cells. -/
theorem Local.stochastic (hl : Local G σ) (hΔ : ∀ v, #(G.neighborFinset v) ≤ Δ)
    (A : (V → Y) → I → ℂ) (hα : 0 ≤ α)
    (hen : ∀ K F : Finset V, F ⊆ K → ∑ s, mass A (cell G σ s K F) ≤ α ^ #F)
    (hx : 0 < x) (hp : 0 < p) (hp' : p ≤ 1) (hq : 0 ≤ q)
    (h : (Fintype.card {y : Y // y ≠ 0} : ℝ) * x * (α / x + 1) + α / x ≤
      p * (1 - p) ^ Δ)
    (hr : (Fintype.card {y : Y // y ≠ 0} : ℝ) * x * (α / x + 1) ≤ q * (1 - p) ^ Δ) :
    SmallSetFlip.IsLocalStochasticSet (law σ A (prior x)) faults q := by
  classical
  intro R
  let c := (Fintype.card {y : Y // y ≠ 0} : ℝ) * x
  have hc : 0 ≤ c := by unfold c; positivity
  rw [← sum_fiberwise _ σ]
  calc
    _ ≤ ∑ s, ∑ t ∈ triples G R, c ^ #t.2.1 *
        (x⁻¹ ^ #t.2.2 * mass A (cell G σ s t.1 t.2.2)) := by
      refine sum_le_sum fun s _ => ?_
      have he : ((univ.filter fun e => R ⊆ faults e).filter fun e => σ e = s) =
          univ.filter (fun e => σ e = s ∧ R ⊆ faults e) := by ext; simp [and_comm]
      rw [he]
      exact hl.fiber_le hx A R s
    _ ≤ ∑ t ∈ triples G R, c ^ #t.2.1 * (α / x) ^ #t.2.2 := by
      rw [sum_comm]
      refine sum_le_sum fun t ht => ?_
      obtain ⟨K, E, F⟩ := t
      obtain ⟨-, -, hk⟩ := mem_triples.mp ht
      have hf : F ⊆ K := hk ▸ subset_union_right
      simp only [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hc _)
      rw [div_eq_mul_inv, mul_pow, mul_comm (α ^ #F)]
      exact mul_le_mul_of_nonneg_left (hen K F hf) (by positivity)
    _ ≤ _ := sum_triples_le hΔ hp hp' hq hc (div_nonneg hα hx.le) h hr R

/-- An explicit choice for alphabets with at most three nonzero labels.
For any target `q` the energy price needs just one inverse power of `Δ + 1`. -/
theorem Local.target (hl : Local G σ) (hΔ : ∀ v, #(G.neighborFinset v) ≤ Δ)
    (A : (V → Y) → I → ℂ) (hY : Fintype.card {y : Y // y ≠ 0} ≤ 3)
    (hα : 0 ≤ α)
    (hen : ∀ K F : Finset V, F ⊆ K → ∑ s, mass A (cell G σ s K F) ≤ α ^ #F)
    (hq : 0 < q) (hq' : 8 * (Δ + 1 : ℝ) * q ≤ 1)
    (ha : 40 * (Δ + 1 : ℝ) * α ≤ q) :
    SmallSetFlip.IsLocalStochasticSet (law σ A (prior (2 * q / 15))) faults q := by
  let p := (2 * (Δ + 1 : ℝ))⁻¹
  let x := 2 * q / 15
  have hp : 0 < p := by unfold p; positivity
  have hp' : p ≤ 1 / 2 := by
    unfold p
    field_simp
    linarith [Nat.cast_nonneg (α := ℝ) Δ]
  have hx : 0 < x := by unfold x; positivity
  have hq₀ : q ≤ p / 4 := by
    unfold p
    field_simp
    linarith
  have hb : α / x ≤ 3 / 8 * p := by
    unfold p x
    field_simp
    linarith
  have hc : 1 / 2 ≤ (1 - p) ^ Δ := by
    have he : (2 * (Δ + 1 : ℝ)) * p = 1 := mul_inv_cancel₀ (by positivity)
    have h := one_add_mul_le_pow (show -2 ≤ -p by linarith) Δ
    rw [← sub_eq_add_neg] at h
    linarith
  have h₁ : (Fintype.card {y : Y // y ≠ 0} : ℝ) * x * (α / x + 1) ≤ q / 2 := by
    refine (mul_le_mul
      (mul_le_mul_of_nonneg_right (show (Fintype.card {y : Y // y ≠ 0} : ℝ) ≤ 3 by
        exact_mod_cast hY) hx.le)
      (show α / x + 1 ≤ 5 / 4 by linarith) (by positivity) (by positivity)).trans_eq ?_
    unfold x
    ring
  unfold x at h₁ hb
  refine hl.stochastic hΔ A hα hen hx hp (by linarith) hq.le ?_ ?_
  · linarith [mul_le_mul_of_nonneg_left hc hp.le]
  · linarith [mul_le_mul_of_nonneg_left hc hq.le]

section Physical

open Matrix LocationChannels
open scoped ComplexOrder MatrixOrder

variable {J N : Type} [Fintype J] [Fintype N] {η : ℝ}
  {X : (V → Y) → S → N → ℂ} {A : V → J → Y → ℂ}

/-- A Pauli path only contributes to its own syndrome. Keep the Kraus indices and
the output basis as a single coordinate of its amplitude vector. -/
def coeff (σ : (V → Y) → S) (X : (V → Y) → S → N → ℂ) (A : V → J → Y → ℂ)
    (u : V → Y) (i : (V → J) × N) : ℂ :=
  (∏ v, A v (i.1 v) (u v)) * X u (σ u) i.2

omit [Fintype Y] [Fintype J] in
theorem prod_mask (A : V → J → Y → ℂ) (j : V → J) (u : V → Y)
    (hF : F ⊆ K) :
    (∏ v, mask A K F v (j v) (u v)) =
      if faults u ∩ K = F then ∏ v, A v (j v) (u v) else 0 := by
  have h : faults u ∩ K = F ↔ ∀ v ∈ K, (u v ≠ 0 ↔ v ∈ F) := by
    constructor
    · intro h v hv
      simp [← h, faults, hv]
    · intro h
      ext v
      by_cases hv : v ∈ K
      · simpa [faults, hv] using h v hv
      · simp [hv, show v ∉ F from fun hd => hv (hF hd)]
  split
  next he =>
    refine prod_congr rfl fun v _ => ?_
    by_cases hv : v ∈ K
    · simp only [mask, hv, ite_true, h.mp he v hv]
    · simp [mask, hv]
  next he =>
    rw [h] at he
    obtain ⟨v, hv'⟩ := not_forall.mp he
    obtain ⟨hv, ht⟩ := not_imp.mp hv'
    exact prod_eq_zero (mem_univ v) (by simp only [mask, hv, ite_true, ht, ite_false])

omit [Fintype S] [DecidableEq Y] [Fintype Y] [Zero Y] in
theorem mass_readout (hd : ∀ u s, X u s ≠ 0 → σ u = s) (A : V → J → Y → ℂ)
    (D : Finset (V → Y)) (s : S) :
    mass (coeff σ X A) (D.filter fun u => σ u = s) =
      ∑ j : V → J, let v := ∑ u ∈ D, (∏ i, A i (j i) (u i)) • X u s
                   (star v ⬝ᵥ v).re := by
  rw [mass, Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  dsimp only
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.sq_norm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_filter, Finset.sum_apply]
  apply congrArg Complex.normSq
  refine sum_congr rfl fun u _ => ?_
  by_cases hu : σ u = s
  · simp [hu, coeff]
  · have hz : X u s = 0 := by by_contra h; exact hu (hd _ _ h)
    simp [hu, hz]

omit [Fintype S] in
theorem cell_pattern (G : SimpleGraph V) [DecidableRel G.Adj] (σ : (V → Y) → S) (s : S)
    (hF : F ⊆ K) :
    cell G σ s K F =
      ((univ.filter fun u => faults u ∩ (K ∪ G.outerBoundary K) = F).filter fun u => σ u = s) := by
  ext u
  simp only [mem_cell, mem_filter, mem_univ, true_and]
  rw [and_comm (a := _ = F) (b := σ u = s)]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨h, hd⟩
    rw [inter_union_distrib_left, h, disjoint_iff_inter_eq_empty.mp hd.symm, union_empty]
  · intro h
    constructor
    · calc
        _ = faults u ∩ (K ∪ G.outerBoundary K) ∩ K := by
          rw [inter_assoc, inter_eq_right.mpr subset_union_left]
        _ = F := by rw [h, inter_eq_left.mpr hF]
    · refine disjoint_left.mpr fun v hv hu => (mem_outerBoundary.mp hv).2 (hF ?_)
      rw [← h]
      exact mem_inter.mpr ⟨hu, mem_union_right _ hv⟩

omit [Fintype S] in
theorem mass_cell (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : ∀ u s, X u s ≠ 0 → σ u = s) (A : V → J → Y → ℂ)
    (hF : F ⊆ K) (s : S) :
    mass (coeff σ X A) (cell G σ s K F) =
      readout X (mask A (K ∪ G.outerBoundary K) F) s := by
  rw [cell_pattern _ _ _ hF, mass_readout hd, readout]
  refine sum_congr rfl fun j _ => ?_
  have hFK : F ⊆ K ∪ G.outerBoundary K := hF.trans subset_union_left
  simp only [out, prod_mask A j _ hFK,
    ite_smul, zero_smul, sum_filter]

omit [DecidableEq S] in
/-- The energy of an exact mask costs one squared amplitude per active site.
The size of the mask outside those sites is irrelevant. -/
theorem energy_mask [DecidableEq J] {j₀ : J} (hn : Hybrid j₀ X A)
    (ha : ∀ v, Small (A v) η) (hF : F ⊆ K) :
    energy X (mask A K F) ≤ (η ^ 2) ^ #F := by
  classical
  have h1 : Contracts (1 : Matrix N N ℂ) :=
    contracts_of_effect (nonneg_iff_posSemidef.2 PosSemidef.one) le_rfl
  have hf := norm_form_le_of_replacements j₀ h1 K (fun u => (hn K u).subnormalized)
    (fun l => block (A l) (l ∈ F) (l ∈ F))
  have hG : (fun l q => if l ∈ K then block (A l) (l ∈ F) (l ∈ F) q
      else gram (A l) (A l) q) =
      (fun l => gram (mask A K F l) (mask A K F l)) :=
    funext fun l => funext fun q => (gram_mask _ _ _ _ _ _).symm
  rw [hG] at hf
  refine le_trans ?_ ((Complex.re_le_norm _).trans (hf.trans ?_))
  · rw [form_gram, sum_comm]
    simp only [energy, readout, Complex.re_sum, one_mulVec, le_refl]
  · refine (prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _)
      fun l _ => (ha l).sum_norm_block_le (l ∈ F) (l ∈ F)).trans ?_
    rw [prod_mul_distrib, prod_ite_mem, inter_eq_right.mpr hF, prod_const,
      ← sq, pow_right_comm]

theorem energy_cell [DecidableEq J] {j₀ : J} (hn : Hybrid j₀ X A)
    (ha : ∀ v, Small (A v) η) (hd : ∀ u s, X u s ≠ 0 → σ u = s)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hF : F ⊆ K) :
    ∑ s, mass (coeff σ X A) (cell G σ s K F) ≤ (η ^ 2) ^ #F := by
  simp only [mass_cell _ hd A hF]
  exact energy_mask hn ha (hF.trans subset_union_left)

omit [Fintype S] in
theorem law_readout (hd : ∀ u s, X u s ≠ 0 → σ u = s) (A : V → J → Y → ℂ)
    (hx : 0 < x) (s : S) :
    readout X A s = ∑ u with σ u = s, law σ (coeff σ X A) (prior x) u := by
  rw [sum_law (prior_pos hx), mass_readout hd]
  rfl

theorem sum_one (hd : ∀ u s, X u s ≠ 0 → σ u = s) (hn : Normalized X A) (hx : 0 < x) :
    ∑ u, law σ (coeff σ X A) (prior x) u = 1 := by
  rw [← sum_fiberwise (s := univ) σ]
  simp only [← law_readout hd A hx]
  exact sum_readout hn

open ClusterChannels ClusterBound ClusterDecoding

variable {κ : Type} {M : κ → Pauli V}

omit [DecidableEq V] in
theorem faults_eq (u : V → F2 × F2) : faults u = Symp.support (err u) := by
  ext v
  simp [faults, Symp.mem_support, err, Prod.ext_iff]
  tauto

omit [Fintype V] in
theorem err_splice (K : Finset V) (u e : V → F2 × F2) :
    err (splice K u e) = err e + restrict K (err e + err u) := by
  have h2 : ∀ a : F2, a + a = 0 := by decide
  funext j
  rcases j with v | v <;> by_cases hv : v ∈ K <;>
    simp [err, splice, ClusterDecoding.restrict, hv, ← add_assoc, h2]

/-- Pauli syndrome fibers are closed under exchange on components of the
co-check graph, independently of the signs and redundancy of the checks. -/
theorem local_syn (M : κ → Pauli V) : Local (coCheck M) (fun u => syn M (err u)) := by
  intro e u hs K hK
  rw [faults_eq, faults_eq] at hK
  have hz := syn_restrict_add_eq_zero hs subset_union_left subset_union_right hK
  dsimp only
  rw [err_splice]
  funext k
  rw [syn, map_add, show Symp.form (M k).toSymp (restrict K (err e + err u)) = 0 from
    congrFun hz k, add_zero]
  rfl

variable [Fintype κ] {B : Type} [Fintype B] [DecidableEq B]
  {φ : (V → F2) × B → ℂ} {code : StabCode V} {L : V → J → Matrix F2 F2 ℂ}

/-- **A randomized Pauli model for independent channels.** For ideal check readout
on any code state with reference, the synthetic local-stochastic rate can be
taken proportional to `(Δ + 1)` times the one-qubit entanglement infidelity.
There is no decoder hypothesis and no need to sample the representative. -/
theorem independent_models [Nonempty J] (hM : code.IsGeneratedBy M)
    (hφ1 : star φ ⬝ᵥ φ = 1) (hφ : ∀ a, (fun b => φ (b, a)) ∈ code.codeSpace)
    (hΔ : ∀ v, #((coCheck M).neighborFinset v) ≤ Δ)
    (hL : ∀ v, IsKrausFamily (L v)) (hq : 0 < q)
    (hq' : 8 * (Δ + 1 : ℝ) * q ≤ 1)
    (he : ∀ v, 120 * (Δ + 1 : ℝ) * infidelity (L v) ≤ q) :
    Models M (syndromeLaw M (productKraus L) φ) q := by
  classical
  obtain ⟨j₀⟩ := ‹Nonempty J›
  let σ := fun u => syn M (err u)
  let X := ClusterChannels.vec M 0 φ
  let A := fun v j => coef (L v j)
  let η := Real.sqrt (q / (40 * (Δ + 1 : ℝ)))
  have hη : η ^ 2 = q / (40 * (Δ + 1 : ℝ)) := Real.sq_sqrt (by positivity)
  have ha : ∀ v, Small (A v) η := by
    intro v
    apply small_of_infidelity (hL v) (Real.sqrt_nonneg _)
    rw [hη, le_div_iff₀ (by positivity)]
    linarith [he v]
  have hn : Hybrid j₀ X A := independent_hybrid j₀ 0 hM hφ1 hL
  have hd : ∀ u s, X u s ≠ 0 → σ u = s := fun _ _ => syn_of_vec_ne hM hφ
  have hx : 0 < 2 * q / 15 := by positivity
  have ho (j : V → J) (s) : out X (fun v => A v (j v)) s =
      act (correct M 0 s * productKraus L j) φ := by
    simp only [X, A, out_vec, op_coef, productKraus]
  rw [← readout_eq_syndromeLaw ho]
  refine Models.of_sample (F := err) (law_nonneg (prior_pos hx) σ (coeff σ X A))
    (sum_one hd hn.normalized hx) ?_ (law_readout hd A hx)
  simp only [← faults_eq]
  refine (local_syn M).target hΔ _ (by decide) (sq_nonneg η)
    (fun _ _ h => energy_cell hn ha hd _ h) hq hq' ?_
  rw [hη, mul_div_cancel₀ _ (by positivity)]

end Physical

end Gibbs

end SyndromeTransfer
