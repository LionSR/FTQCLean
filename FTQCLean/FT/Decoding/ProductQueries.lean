/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.LDPC.GoodExpanderCodes
import FTQCLean.FT.Decoding.SyndromePacking.ObservableQueries
import FTQCLean.Stabilizer.ProductCodes.HGP.Parameters

/-!
# Logical sign prediction in a hypergraph product

A classical experiment occupies one of several disjoint columns, with a
clean remainder. Each column may consume the same local stochastic
probability budget because a prescribed nonempty set can occur in only
one of them. A single logical `X` sign reads the parity of the target
sites of all columns. The number of probes spreads over the columns,
even when redundant checks of the first matrix are removed.

The logical pair and distances use the hypergraph product construction
of Tillich and Zémor, arXiv:0903.0566, Theorem 15 and Lemma 17.
-/

open Matrix Finset Module SyndromePacking SyndromePacking.Observable

namespace ProductSlice.Queries

variable {V W X Y R : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype R] [DecidableEq R]
  {μ : Finset V → ℝ} {p θ α : ℝ} {b d : ℕ}

/-- A subprobability distribution of mass `θ` that can be completed
to a local stochastic law at rate `p`. -/
structure Part (μ : Finset V → ℝ) (θ p : ℝ) : Prop where
  nonneg : ∀ F, 0 ≤ μ F
  total : ∑ F, μ F = θ
  completion : ∃ ρ, IsLocalStochastic ρ (fun _ => p) ∧ μ ≤ ρ

/-- Column of the first qubit block. -/
def column (j : W) : V ↪ V × W := ⟨fun i => (i, j), fun _ _ h => congrArg Prod.fst h⟩

/-- Place a subprobability in each column without simultaneous
activation, then put all remaining mass at the empty set. -/
noncomputable def exclusive (W : Type*) [Fintype W] [DecidableEq W]
    (μ : Finset V → ℝ) (θ α : ℝ) (F : Finset (V × W)) : ℝ :=
  α * ∑ j : W, push (column j) μ F +
    if F = ∅ then 1 - Fintype.card W * (α * θ) else 0

theorem exclusive_event (μ : Finset V → ℝ) (θ α : ℝ)
    (P : Finset (V × W) → Prop) [DecidablePred P] :
    ∑ F with P F, exclusive W μ θ α F =
      α * ∑ j : W, (∑ D with P (D.map (column j)), μ D) +
        if P ∅ then 1 - Fintype.card W * (α * θ) else 0 := by
  simp only [exclusive, sum_add_distrib, ← mul_sum, sum_ite_eq', mem_filter, mem_univ, true_and]
  rw [sum_comm]
  simp_rw [push_event]

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
theorem column_unique {T : Finset (V × W)} {v : V × W} (hv : v ∈ T)
    {j : W} {D : Finset V} (h : T ⊆ D.map (column j)) : j = v.2 := by
  obtain ⟨i, _, he⟩ := mem_map.mp (h hv)
  exact congrArg Prod.snd he

/-- The full rate is available in each column independently of how
many possible columns there are. -/
theorem Part.localStochastic (hμ : Part μ θ p) (hp : 0 ≤ p)
    (ha : 0 ≤ α) (ha' : α ≤ 1) (hs : Fintype.card W * (α * θ) ≤ 1) :
    IsLocalStochastic (exclusive W μ θ α) (fun _ => p) := by
  have ht : ∑ F, exclusive W μ θ α F = 1 := by
    have h := exclusive_event μ θ α (fun _ : Finset (V × W) => True)
    simpa [hμ.total, mul_left_comm α (Fintype.card W : ℝ)] using h
  refine ⟨fun F => ?_, ht, fun T => ?_⟩
  · exact add_nonneg (mul_nonneg ha (sum_nonneg fun _ _ =>
      sum_nonneg fun D _ => hμ.nonneg D)) (ite_nonneg (sub_nonneg.mpr hs) le_rfl)
  rcases T.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · simp [ht]
  rw [exclusive_event, ite_eq_right (show ¬T ⊆ ∅ from fun h => notMem_empty v (h hv)),
    add_zero, sum_eq_single_of_mem v.2 (mem_univ _)]
  · obtain ⟨ρ, hρ, hle⟩ := hμ.completion
    have h := (push_ls (column (V := V) v.2) hp hρ).sum_superset_le T
    rw [push_event] at h
    exact (mul_le_of_le_one_left (sum_nonneg fun D _ => hμ.nonneg D) ha').trans
      ((sum_le_sum fun D _ => hle D).trans h)
  · exact fun j _ hj => sum_eq_zero fun D hD =>
      (hj (column_unique hv (mem_filter.mp hD).2)).elim

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
/-- A qubit on a given column of the physical product. -/
theorem column_map (X Y : Type*) (j : W) (D : Finset V) :
    (D.map (column j)).map (Function.Embedding.inl (β := X × Y)) =
      D.map (coord X Y j) := by rw [Finset.map_map]; rfl

/-- Syndrome simulation for a single column, reindexing the checks
through `e`. The map `e` need not be surjective or injective. -/
def simulate (e : X → R) (j : W) (σ : R → F2) := CSSCode.placeColumn j (σ ∘ e)

/-- The source probes needed by a given column. -/
def requested (e : X → R) (Q : Finset (X × W)) (j : W) : Finset R :=
  (Q.filter fun u => u.2 = j).image fun u => e u.1

omit [Fintype W] [Fintype R] [Fintype X] [DecidableEq X] in
theorem simulation {e : X → R} {Q : Finset (X × W)} {j : W} {σ σ' : R → F2}
    (he : ∀ i ∈ requested e Q j, σ i = σ' i) (x : X × W) (hx : x ∈ Q) :
    simulate e j σ x = simulate e j σ' x := by
  by_cases h : x.2 = j
  · have hg := he (e x.1) (mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, h⟩, rfl⟩)
    simp [simulate, CSSCode.placeColumn, h, hg]
  · simp [simulate, CSSCode.placeColumn, h]

omit [Fintype R] [Fintype X] [DecidableEq X] in
theorem requested_le (e : X → R) (Q : Finset (X × W)) :
    ∑ j, #(requested e Q j) ≤ #Q := by
  refine le_trans (sum_le_sum (s := univ) fun j _ =>
    show #(requested e Q j) ≤ #(Q.filter fun u => u.2 = j) from card_image_le) ?_
  rw [sum_card_fiberwise_eq_card_filter Q univ Prod.snd]
  simp

omit [Fintype R] [DecidableEq R] in
theorem risk_eq {H : Matrix R V F2} {A : Matrix X V F2}
    {e : X → R} (he : ∀ x, A.row x = H.row (e x)) (B : Matrix Y W F2)
    (i : V) (δ : (X × W → F2) → F2) (μ : Finset V → ℝ) (θ α : ℝ) :
    signRisk (hgpHX A B) (hgpLogicalX X Y i fun _ => 1)
        (push Function.Embedding.inl (exclusive W μ θ α)) δ =
      α * (∑ j, BranchCode.Blocks.risk H i μ (δ ∘ simulate e j)) +
        if δ 0 ≠ 0 then 1 - Fintype.card W * (α * θ) else 0 := by
  have hm (f : V → F2) : A *ᵥ f = (H *ᵥ f) ∘ e := by
    funext x
    exact congrArg (fun a => a ⬝ᵥ f) (he x)
  rw [signRisk, push_event, exclusive_event]
  have hsig (j : W) (D : Finset V) : hgpHX A B *ᵥ F2.indicator (D.map (coord X Y j)) =
      simulate e j (H *ᵥ F2.indicator D) := by
    rw [← place_indicator, syndrome_place, hm]
    rfl
  have hx (j : W) (D : Finset V) :
      hgpLogicalX X Y i (fun _ : W => 1) ⬝ᵥ F2.indicator (D.map (coord X Y j)) =
        F2.indicator D i := by
    rw [← place_indicator, place, hgpLogicalX_dotProduct_hgpLogicalZ, mul_one]
  have hz : F2.indicator (∅ : Finset (ProductSlice.Q V X W Y)) = 0 := by ext; simp
  simp only [column_map, hsig, hx, map_empty, hz, mulVec_zero, dotProduct_zero,
    BranchCode.Blocks.risk, Function.comp_apply]

omit [Fintype R] [Fintype X] [DecidableEq X] in
/-- A linear lower bound in the number of queries transfers by
adding the intercepts and charging every query at most once. -/
theorem aggregate (e : X → R) (Q : Finset (X × W)) {g : W → ℝ}
    {C D : ℝ} (hd : 0 ≤ D) (hl : ∀ j, C - D * #(requested e Q j) ≤ g j) :
    Fintype.card W * C - D * #Q ≤ ∑ j, g j := by
  have h := sum_le_sum (s := univ) fun j _ => hl j
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, ← mul_sum, ← Nat.cast_sum] at h
  have hq := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (requested_le e Q)) hd
  exact (sub_le_sub_left hq _).trans h

omit [Fintype R] [DecidableEq R] in
theorem fixed_lower {H : Matrix R V F2} {A : Matrix X V F2}
    {e : X → R} (he : ∀ x, A.row x = H.row (e x)) (B : Matrix Y W F2) (i : V)
    (ha : 0 ≤ α) (hs : Fintype.card W * (α * θ) ≤ 1)
    {C D : ℝ} (hd : 0 ≤ D)
    (hl : ∀ Q δ, Reads Q δ → C - D * #Q ≤ BranchCode.Blocks.risk H i μ δ)
    {Q : Finset (X × W)} {δ : (X × W → F2) → F2} (hc : Reads Q δ) :
    α * (Fintype.card W * C - D * #Q) ≤
      signRisk (hgpHX A B) (hgpLogicalX X Y i fun _ => 1)
        (push Function.Embedding.inl (exclusive W μ θ α)) δ := by
  classical
  rw [risk_eq he]
  refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left ?_ ha)
    (ite_nonneg (sub_nonneg.mpr hs) le_rfl)
  exact aggregate e Q hd fun j => hl _ _ fun _ _ h => hc _ _ (simulation h)

omit [Fintype R] [DecidableEq R] in
theorem quiet_lower {H : Matrix R V F2} {A : Matrix X V F2}
    {e : X → R} (he : ∀ x, A.row x = H.row (e x)) (B : Matrix Y W F2) (i : V)
    (hμ : Part μ θ p) (ha : 0 ≤ α) (hs : Fintype.card W * (α * θ) ≤ 1 / 2)
    {C D : ℝ} (hc : C ≤ θ) (hd : 0 ≤ D)
    (hl : ∀ Q, C - D * #Q ≤ Quiet.loss H i μ Q)
    {Q : Finset (X × W)} {δ : (X × W → F2) → F2} (hz : Quiet.OnZero Q δ) :
    α * (Fintype.card W * C - D * #Q) ≤
      signRisk (hgpHX A B) (hgpLogicalX X Y i fun _ => 1)
        (push Function.Embedding.inl (exclusive W μ θ α)) δ := by
  classical
  rw [risk_eq he]
  by_cases hδ : δ 0 = 0
  · rw [ite_eq_right (not_not.mpr hδ), add_zero]
    refine mul_le_mul_of_nonneg_left (aggregate e Q hd fun j => ?_) ha
    refine (hl (requested e Q j)).trans
      (sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ ?_) (fun F _ _ => hμ.nonneg F))
    intro F _ hF
    have hzero (x) (hx : x ∈ Q) : simulate e j (H *ᵥ F2.indicator F) x = 0 := by
      rw [simulation (σ' := 0) (fun _ hi => hF.2 _ hi) x hx]
      simp [simulate, CSSCode.placeColumn]
    rw [Function.comp_apply, hz _ hzero, hδ, F2.indicator_apply, ite_eq_left hF.1]
    exact zero_ne_one
  · rw [ite_eq_left hδ]
    refine le_add_of_nonneg_of_le (mul_nonneg ha
      (sum_nonneg fun _ _ => sum_nonneg fun F _ => hμ.nonneg F)) ?_
    calc
      _ ≤ α * (Fintype.card W * θ) := mul_le_mul_of_nonneg_left
        ((sub_le_self _ (by positivity)).trans (mul_le_mul_of_nonneg_left hc (by positivity))) ha
      _ ≤ _ := by rw [mul_left_comm]; linarith

omit [DecidableEq W] in
/-- Number of sites in the support of a row logical, including all
columns of the first block. -/
theorem weight (X Y : Type*) [Fintype X] [Fintype Y] (i : V) :
    hammingNorm (hgpLogicalX X Y i (fun _ : W => 1)) = Fintype.card W := by
  simp only [hammingNorm, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [hgpLogicalX]

omit [DecidableEq W] in
theorem weight_first (X Y : Type*) (i : V) :
    hammingNorm (hgpLogicalX X Y i (fun _ : W => 1) ∘ Function.Embedding.inl) =
      Fintype.card W := by
  simp only [hammingNorm, card_filter, Fintype.sum_prod_type]
  simp [hgpLogicalX]

omit [DecidableEq V] [Fintype X] [Fintype Y] [DecidableEq Y] in
/-- When phase noise is confined to the first block, the effective row
weight entering `Observable.sign_upper` is just that of `A`. -/
theorem weight_rows {A : Matrix X V F2} (B : Matrix Y W F2) (ha : A.RowWeightLe b) :
    ((hgpHX A B).submatrix id Function.Embedding.inl).RowWeightLe b := by
  rintro ⟨x, j⟩
  refine le_trans ?_ (ha x)
  let G := (hgpHX A B).submatrix id Function.Embedding.inl
  let S := univ.filter fun u => G (x, j) u ≠ 0
  have hs {u} (h : u ∈ S) : j = u.2 ∧ A x u.1 ≠ 0 := by
    rcases u with ⟨v, k⟩
    simpa [S, G, hgpHX_apply_inl] using h
  have hi : Set.InjOn Prod.fst (S : Set (V × W)) := fun _ h _ k he =>
    Prod.ext he ((hs h).1.symm.trans (hs k).1)
  change #S ≤ #(univ.filter fun v => A x v ≠ 0)
  classical
  rw [← card_image_of_injOn hi]
  exact card_le_card (image_subset_iff.mpr fun u hu => mem_filter.mpr ⟨mem_univ _, (hs hu).2⟩)

/-- Chosen logical observable in the product with a repetition code of
length `ℓ+1`. Its sign depends on every column. -/
abbrev logical (X : Type*) (i : V) (ℓ : ℕ) :=
  hgpLogicalX X (Fin ℓ) i (fun _ : Fin (ℓ + 1) => 1)

/-- Parameters certified by the construction. The observable is
minimum weight and has an explicit anticommuting partner. -/
structure Test (A : Matrix X V F2) (i : V) (b d ℓ : ℕ) : Prop where
  row : A.RowWeightLe (b + 1)
  col : A.ColWeightLe 2
  rowX : (hgpHX A (openRepCheck ℓ)).RowWeightLe (b + 3)
  colX : (hgpHX A (openRepCheck ℓ)).ColWeightLe 2
  rowZ : (hgpHZ A (openRepCheck ℓ)).RowWeightLe 4
  colZ : (hgpHZ A (openRepCheck ℓ)).ColWeightLe (b + 1)
  active : ((hgpHX A (openRepCheck ℓ)).submatrix id
    Function.Embedding.inl).RowWeightLe (b + 1)
  distanceX : (CSSCode.hgp A (openRepCheck ℓ)).xDistance = (ℓ + 1 : ℕ)
  distanceZ : (CSSCode.hgp A (openRepCheck ℓ)).ZDistGE d
  weight : hammingNorm (logical X i ℓ) = ℓ + 1
  commutes : logical X i ℓ ∈ (CSSCode.hgp A (openRepCheck ℓ)).C_Z.dual
  conjugate : ∃ z ∈ (CSSCode.hgp A (openRepCheck ℓ)).C_X.dual,
    logical X i ℓ ⬝ᵥ z = 1

omit [DecidableEq R] in
/-- A classical detector with protected bit `i` gives a quantum test
of independently selectable `X` distance. We remove dependent rows
using only a subset of the source syndrome entries. -/
theorem build {H : Matrix R V F2} {i : V} (hb : 0 < b)
    (hr : H.RowWeightLe (b + 1)) (hc : H.ColWeightLe 2)
    (hd : ∀ D, fiber H 0 D → D.Nonempty → d ≤ #D)
    (hi : ∃ f, H *ᵥ f = 0 ∧ f i = 1) (ℓ : ℕ) :
    ∃ (n : ℕ) (A : Matrix (Fin n) V F2) (e : Fin n → R),
      (∀ x, A.row x = H.row (e x)) ∧ Test A i b d ℓ := by
  obtain ⟨n, A, hA, hker, hrow, hcol⟩ := LinearCode.exists_linearIndependent_rows H
  choose e he using hrow
  have hr' : A.RowWeightLe (b + 1) := fun x => by rw [he]; exact hr _
  have hc' : A.ColWeightLe 2 := fun v => (hcol v).trans (hc v)
  obtain ⟨f, hf, hi⟩ := hi
  have hmem : f ∈ LinearCode.ofCheck A := by rw [hker]; exact LinearCode.mem_ofCheck.mpr hf
  have hn : LinearCode.ofCheck A ≠ ⊥ := by
    intro hz
    rw [hz, Submodule.mem_bot] at hmem
    exact zero_ne_one ((congrFun hmem i).symm.trans hi)
  refine ⟨n, A, e, he, hr', hc',
    rowWeightLe_hgpHX (r₁w := b + 1) (c₂w := 2) hr' (colWeightLe_openRepCheck ℓ),
    colWeightLe_hgpHX hc' (rowWeightLe_openRepCheck ℓ),
    rowWeightLe_hgpHZ hc' (rowWeightLe_openRepCheck ℓ),
    (colWeightLe_hgpHZ hr' (colWeightLe_openRepCheck ℓ)).mono (by omega),
    weight_rows _ hr', ?_, ?_, ?_, ?_, ?_⟩
  · rw [CSSCode.xDistance_hgp_of_linearIndependent _ _ hA hn,
      minDist_ofCheck_openRepCheck]
  · rw [← CSSCode.le_zDistance_iff]
    refine le_trans ?_ (CSSCode.min_minDist_le_zDistance_hgp A _)
    rw [ofCheck_openRepCheck_transpose_eq_bot, LinearCode.minDist_bot, min_top_right,
      hker, LinearCode.natCast_le_minDist_ofCheck_iff]
    intro x hx hw hk
    have hm : (F2.support x).Nonempty := by
      obtain ⟨v, hv⟩ := Function.ne_iff.mp hx
      exact ⟨v, F2.mem_support.mpr hv⟩
    have hy := hd _ (by rw [fiber, F2.indicator_support]; exact hk) hm
    exact hw.not_ge ((F2.card_support x) ▸ hy)
  · rw [logical, weight, Fintype.card_fin]
  · exact hgpLogicalX_mem_dual_C_Z A _ i
      (by rw [ofCheck_openRepCheck_eq_span]; exact Submodule.mem_span_singleton_self _)
  · refine ⟨_, hgpLogicalZ_mem_dual_C_X A _ hmem 0, ?_⟩
    rw [logical, hgpLogicalX_dotProduct_hgpLogicalZ, hi, one_mul]

/-- The matching upper bound on the same observable and fault
locations. The decision is fixed before the law is chosen. -/
theorem Test.upper {ℓ : ℕ} {A : Matrix X V F2} {i : V} (h : Test A i b d ℓ)
    (hb : 0 < b) (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) (hr : BranchCode.Blocks.base b p ≤ 1)
    (t : ℕ) :
    ∃ Q δ, #Q ≤ (ℓ + 1) * Quiet.full b t ∧ Reads Q δ ∧
      ∀ ρ, IsLocalStochastic ρ (fun _ => p) →
        signRisk (hgpHX A (openRepCheck ℓ)) (logical X i ℓ) (push Function.Embedding.inl ρ) δ ≤
          (ℓ + 1 : ℝ) * (BranchCode.Blocks.base b p ^ min d (t + 1) / b) := by
  have he := sign_upper h.distanceZ (H := hgpHX A (openRepCheck ℓ)) rfl h.commutes
    Function.Embedding.inl h.active hb hp hp' hr t
  simpa only [logical, weight_first, Fintype.card_fin, Nat.cast_add, Nat.cast_one] using he

open BranchCode

/-- Branching matrix with `n` branching levels followed by an arbitrary
tail. Its minimum classical distance is at least `N−n`. -/
theorem build_tree (b N n : ℕ) [NeZero b] [NeZero N] (ℓ : ℕ) :
    ∃ (r : ℕ) (A : Matrix (Fin r) (Node b N n) F2) (e : Fin r → Node b N n),
      (∀ x, A.row x = (H b N n).row (e x)) ∧ Test A (root b N n) b (N - n) ℓ := by
  refine build (NeZero.pos b) row_width column_width (fun _ => tail_distance)
    ⟨F2.indicator (path n 0), path_kernel n 0, ?_⟩ ℓ
  exact ite_eq_left (root_mem n 0)

section Masks

variable {N n : ℕ} [NeZero b] {Ω : Type*} [Fintype Ω] {S : Ω → Finset (Fin N)}
  {w w' : Ω → ℝ} {κ : ℝ}

/-- The subprobability on the chosen path, without the atom added
for the clean remainder. Allows thinning the mask weights. -/
noncomputable def active (b n : ℕ) [NeZero b] (S : Ω → Finset (Fin N)) (w : Ω → ℝ)
    (κ : ℝ) (D : Finset (Node b N n)) : ℝ :=
  κ * along b n S w 1 D

theorem active_prob (P : Finset (Node b N n) → Prop) [DecidablePred P] :
    ∑ D with P D, active b n S w κ D =
      κ / (b : ℝ) ^ N * ∑ a : (Fin N → Fin b) × Ω with P (pattern n a.1 (S a.2)), w a.2 := by
  simp only [active, ← mul_sum, along_prob, sub_self, ite_self, add_zero, ← mul_assoc, mul_one_div]

theorem active_part (hw : MaskLaw b n S w κ p) (hw' : ∀ x, 0 ≤ w' x) (hle : w' ≤ w) :
    Part (active b n S w' κ) (κ * ∑ x, w' x) p := by
  have hk := hw.lo
  have hb := NeZero.pos b
  have he (D : Finset (Node b N n)) :
      active b n S w' κ D =
        κ / (b : ℝ) ^ N *
          ∑ a : (Fin N → Fin b) × Ω with pattern n a.1 (S a.2) = D, w' a.2 := by
    simp [active, along, ← mul_assoc, div_eq_mul_inv]
  refine ⟨fun D => ?_, ?_, along b n S w κ, hw.localStochastic, fun D => ?_⟩
  · rw [he]
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => hw' _)
  · have ha := active_prob (S := S) (w := w') (κ := κ)
      (fun _ : Finset (Node b N n) => True)
    simpa [Fintype.sum_prod_type, ← mul_assoc, div_mul_cancel₀ _ (show (b : ℝ) ^ N ≠ 0
      by positivity)] using ha
  · rw [he, along]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
      (sum_le_sum fun a _ => hle a.2) (by positivity))
      (ite_nonneg (sub_nonneg.mpr hw.hi) le_rfl)

open BranchCode.Blocks
variable {m k : ℕ} [NeZero (k * (2 * m))]

/-- The balanced masks applied to the unpadded part of the tree,
without mixing the clean remainder into each column. -/
noncomputable def source (b : ℕ) [NeZero b] (h : k * (2 * m) ≤ N) (p : ℝ) :=
  active b (k * (2 * m)) (fun x => pad h (flatten x))
    (product fun _ : Fin k => balanced m) (share b m k k p)

theorem source_part (h : k * (2 * m) ≤ N) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    Part (source b h p) (share b m k k p) p := by
  have hw := (balanced_mask (b := b) m le_rfl hp hp').pad h
  simpa only [source, hw.total, mul_one] using active_part hw hw.nonneg le_rfl

variable [NeZero N]

theorem source_lower (h : k * (2 * m) ≤ N) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (Q : Finset (Node b N (k * (2 * m)))) (δ : (Node b N (k * (2 * m)) → F2) → F2)
    (hc : Reads Q δ) :
    share b m k k p / 2 - share b m k k p / 2 / (b : ℝ) ^ (k * (2 * m) - 1) * #Q ≤
      risk (H b N _) (root b N _) (source b h p) δ := by
  have hw := (balanced_mask (b := b) m le_rfl hp hp').pad h
  have h₁ : MaskLaw b (k * (2 * m)) (fun x => pad h (flatten x))
      (product fun _ : Fin k => balanced m) 1 1 := by
    refine ⟨hw.nonneg, hw.total, zero_le_one, le_rfl, zero_le_one, fun j T _ => ?_⟩
    rw [one_mul, one_pow, mul_one]
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x _ _ => hw.nonneg x)).trans
      (hw.total.le.trans (one_le_pow₀ (by exact_mod_cast NeZero.pos b)))
  simp only [risk, source, active, ← mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (h₁.paired flip flip_product _ #(hits Q) ?_) hw.lo)
  · have hfrac := excluded_frac (show k * (2 * m) - 1 ≤ N by omega)
      (hits_card Q)
    have hle := mul_le_mul_of_nonneg_left hfrac hw.lo
    rw [div_mul_eq_mul_div, mul_div_assoc]
    linarith
  intro x
  refine ⟨hits Q, le_rfl, fun f hf => ?_⟩
  have he := hc (H b N _ *ᵥ F2.indicator (pattern _ f (pad h (flatten x))))
    (H b N _ *ᵥ F2.indicator (pattern _ f (pad h (univ \ flatten x)))) fun y hy =>
      prefix_same h f _ y fun hz hp' =>
        hf (mem_biUnion.mpr ⟨y, hy, mem_filter.mpr ⟨mem_univ _, hz, hp'⟩⟩)
  have hr : root b N (k * (2 * m)) ∈ pattern _ f (pad h univ) :=
    mem_pattern.mpr ⟨mem_pad_univ.mpr (NeZero.pos _), mem_path.mp (root_mem _ f)⟩
  simp only [flip_flatten]
  by_contra! hn
  have hz := congrFun (prefix_add h f (flatten x)) (root b N _)
  rw [Pi.add_apply, ← hn.1, ← hn.2, he, CharTwo.add_self_eq_zero,
    F2.indicator_apply, ite_eq_left hr] at hz
  exact zero_ne_one hz

end Masks

/-- Fractional scaling up to the total probability cap. -/
theorem scale (M θ : ℝ) : ∃ α : ℝ, 0 ≤ α ∧ α ≤ 1 ∧ M * (α * θ) = min 1 (M * θ) := by
  rcases le_total (M * θ) 1 with h | h
  · exact ⟨1, zero_le_one, le_rfl, by rw [one_mul, min_eq_right h]⟩
  have hn : 0 < M * θ := zero_lt_one.trans_le h
  refine ⟨(M * θ)⁻¹, inv_nonneg.mpr hn.le, inv_le_one_of_one_le₀ h, ?_⟩
  rw [min_eq_left h, mul_left_comm, inv_mul_cancel₀ hn.ne']

open BranchCode.Blocks

/-- **Multiplicative cost of a logical sign.** Put one active balanced
prefix in a random column. Once `(ℓ+1) share ≥ 1` the prefactor is
one half. The hidden endpoints are then spread over `(ℓ+1) b^(n−1)`
positions. The distance in the conjugate sector remains adjustable by
the clean tail. -/
theorem fixed {m k N : ℕ} [NeZero b] [NeZero (k * (2 * m))] [NeZero N]
    (h : k * (2 * m) ≤ N) (hp : 0 ≤ p) (hp' : p ≤ 1) (ℓ : ℕ) :
    ∃ (r : ℕ) (A : Matrix (Fin r) (Node b N (k * (2 * m))) F2)
      (ρ : Finset (Node b N (k * (2 * m)) × Fin (ℓ + 1)) → ℝ),
      Test A (root b N _) b (N - k * (2 * m)) ℓ ∧
      IsLocalStochastic ρ (fun _ => p) ∧
      ∀ Q δ, Reads Q δ →
        min 1 ((ℓ + 1 : ℝ) * share b m k k p) / 2 *
          (1 - #Q / ((ℓ + 1 : ℝ) * b ^ (k * (2 * m) - 1))) ≤
            signRisk (hgpHX A (openRepCheck ℓ)) (logical (Fin r) (root b N _) ℓ)
              (push Function.Embedding.inl ρ) δ := by
  obtain ⟨r, A, e, he, ht⟩ := build_tree b N (k * (2 * m)) ℓ
  obtain ⟨α, ha, ha', hα⟩ := scale (ℓ + 1) (share b m k k p)
  have hs : Fintype.card (Fin (ℓ + 1)) * (α * share b m k k p) ≤ 1 := by
    rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one, hα]
    exact min_le_left _ _
  refine ⟨r, A, _, ht, (source_part h hp hp').localStochastic hp ha ha' hs,
    fun Q δ hc => ?_⟩
  have hθ := (share_bounds b m k k hp hp').1
  refine le_trans ?_ (fixed_lower he (openRepCheck ℓ) (root b N _) ha hs
    (by positivity) (source_lower h hp hp') hc)
  rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one, ← hα]
  have hb := NeZero.pos b
  exact le_of_eq (by field_simp)

section QuietProduct

open Quiet Quiet.Tree

variable {t T N : ℕ} [NeZero b]

/-- Mass needed per column to realize the exact affine bound on the
quiet branch, after clipping its heavy endpoints. -/
noncomputable def budget (b t : ℕ) (p : ℝ) : ℝ :=
  p ^ (t + 1) * ((b : ℝ) ^ t + full b t * (1 - b * p))

/-- Probability carried by an individual endpoint at depth `t`. -/
noncomputable def slope (b t : ℕ) (p : ℝ) : ℝ := p ^ (t + 1) * (1 - b * p)

omit [NeZero b] in
theorem affine (b t : ℕ) (q p : ℝ) :
    budget b t p - slope b t p * q = value b t (q - full b t) p := by
  unfold budget slope value
  ring

noncomputable def stopped (b t : ℕ) [NeZero b] (h : T + 2 ≤ N) (p : ℝ) :=
  active b (T + 2) (fun j => pad h (Iic j)) (clip b t p) p

theorem stopped_part (h : T + 2 ≤ N) (hf : Fits b t T p) (hp : 0 ≤ p)
    (hp' : p ≤ 1) (hq : b * p ≤ 1) : Part (stopped b t h p) (budget b t p) p := by
  have hw := active_part ((mask T hp hp' hq).pad h) (clip_nonneg t hp hq)
    (clip_le hf hp hp' hq)
  rw [clip_sum _ _ hf.depth, full_succ, Nat.cast_add, Nat.cast_pow, mul_pow, pow_succ,
    pow_succ] at hw
  unfold stopped
  convert hw using 1
  unfold budget
  rw [pow_succ]
  ring

variable [NeZero N]

theorem stopped_loss (h : T + 2 ≤ N) (hf : Fits b t T p) (hp : 0 ≤ p)
    (hp' : p ≤ 1) (hq : b * p ≤ 1) (Q : Finset (Node b N (T + 2))) :
    budget b t p - slope b t p * #Q ≤
      loss (H b N _) (root b N _) (stopped b t h p) Q := by
  rw [affine, loss, stopped, active_prob]
  refine (clipped h hf hp hp' hq Q).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun a _ _ => clip_nonneg t hp hq a.2)
  intro a ha
  refine mem_filter.mpr ⟨mem_univ _, ?_, fun x hx => endpoint_quiet h a ?_⟩
  · refine mem_pattern.mpr ⟨mem_pad.mpr ⟨by simp [root], mem_Iic.mpr ?_⟩,
      mem_path.mp (root_mem _ _)⟩
    exact Fin.zero_le _
  · exact fun he => (mem_filter.mp ha).2 (he.symm ▸ hx)

/-- The affine bound on all-zero transcripts scales across columns.
The factor `α` enforces that at least half of the probability remains
on the empty error, with no rescaling when total mass fits. -/
theorem quiet (h : T + 2 ≤ N) (hf : Fits b t T p) (hp : 0 ≤ p)
    (hp' : p ≤ 1) (hq : b * p ≤ 1) (ℓ : ℕ) :
    ∃ (r : ℕ) (A : Matrix (Fin r) (Node b N (T + 2)) F2)
      (ρ : Finset (Node b N (T + 2) × Fin (ℓ + 1)) → ℝ) (α : ℝ),
      Test A (root b N _) b (N - (T + 2)) ℓ ∧
      IsLocalStochastic ρ (fun _ => p) ∧ 0 ≤ α ∧
      (ℓ + 1 : ℝ) * (α * budget b t p) = min (1 / 2) ((ℓ + 1 : ℝ) * budget b t p) ∧
      ∀ Q δ, OnZero Q δ →
        α * ((ℓ + 1 : ℝ) * budget b t p - slope b t p * #Q) ≤
          signRisk (hgpHX A (openRepCheck ℓ)) (logical (Fin r) (root b N _) ℓ)
            (push Function.Embedding.inl ρ) δ := by
  obtain ⟨r, A, e, he, ht⟩ := build_tree b N (T + 2) ℓ
  obtain ⟨α, ha, ha', hα⟩ := scale (2 * (ℓ + 1)) (budget b t p)
  have hh : (ℓ + 1 : ℝ) * (α * budget b t p) = min (1 / 2) ((ℓ + 1 : ℝ) * budget b t p) := by
    rw [← mul_right_inj' (show (2 : ℝ) ≠ 0 by norm_num), mul_min_of_nonneg _ _ (by norm_num),
      ← mul_assoc 2, ← mul_assoc 2 (ℓ + 1 : ℝ) (budget b t p), hα]
    norm_num
  have hs : Fintype.card (Fin (ℓ + 1)) * (α * budget b t p) ≤ 1 / 2 := by
    rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one, hh]
    exact min_le_left _ _
  have hμ := stopped_part h hf hp hp' hq
  refine ⟨r, A, _, α, ht, hμ.localStochastic hp ha ha' (hs.trans (by norm_num)),
    ha, hh, fun Q δ hc => ?_⟩
  have hd : 0 ≤ slope b t p := mul_nonneg (by positivity) (sub_nonneg.mpr hq)
  simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using
    quiet_lower he (openRepCheck ℓ) (root b N _) hμ ha hs le_rfl hd
      (stopped_loss h hf hp hp' hq) hc

end QuietProduct

end ProductSlice.Queries
