/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CodeGrowthStep

/-!
# Growing a rectangular surface-code patch by merging it with fresh qubits

§17.3.4 (Protocol 17.7, step 2): "we can merge this small patch of surface code with other
patches using merge operations. If the additional patches are in the `|0⟩` state, then we can
resolve the merge ambiguity by pairing any extra defects with the boundaries of the new patches
and the logical state remains the magic state we want." The `LatticeSurgery.Seam` model merges
two patches of the same size only. This file models the merge of a rectangular patch with a
fresh region into a larger rectangle, for **unequal sizes**, as a noisy growth step of
`FTQCLean.FT.CodeGrowthStep`.

## The patches

`rect a b`: the `a × b` rectangular patch, the hypergraph product of the repetition codes of
lengths `a + 1` and `b + 1` (`(a + 1)(b + 1) + a b` qubits), with `X̄` the row `j₁ = 0` (length
`b + 1`) and `Z̄` the column `j₂ = 0` (length `a + 1`); `protX`, `protZ`: its `X` and `Z`
distances are `b + 1` and `a + 1` (`CSSCode.min_minDist_le_xDistance_hgp`).

## The two merges

* `grow₁ h` (`a ≤ a'`): the `a × b` patch, embedded by `emb₁` in the `a' × b` patch, with the
  new qubits in `|0⟩` (a fresh `|0̄⟩` region of `a' - a` rows), merged into the `a' × b` patch.
  Every `Z` check is old; the `X` checks of rows `≥ a` are new, with gauge `gauge₁` (prefix sums
  of their outcomes, on the new qubits). `sum_new_HX`: the product of the new `X` checks is `X`
  on row `a` times `X` on row `a'`, i.e. **the merge measures `X̄ X̄`** of the small patch and the
  fresh region.
* `grow₂ h` (`b ≤ b'`): the same along the second coordinate with the new qubits in `|+⟩`;
  `sum_new_HZ`: **the merge measures `Z̄ Z̄`**.
* `grow₁_protX`, `grow₁_protZ`, `grow₂_protX`, `grow₂_protZ`: the four decoding problems have
  distance `≥` the size of the smaller patch plus one: for the new-check type, the old checks
  are those of the small patch, whose distance protects the observable.
* `shift_xL_prep₁`, `zph_zL_prep₁` (and `₂`): the preparation carries `X̄`, `Z̄` of the small
  patch to those of the grown one.

## A stage

`Stage`: the `m × m` patch grown to the `m' × m'` patch by `grow₁` then `grow₂`, each with
`T + 1` noisy rounds, `X` and `Z` faults and cluster-halving decoders. `Stage.gadget`: the stage
as a gadget from the code space of `rect m m` to that of `rect m' m'`; **`Stage.ideal_magic`**:
its ideal operation carries the magic state `α |0̄⟩ + β |1̄⟩` of the small patch to a nonzero
multiple of that of the large patch; **`Stage.witnessed`**: it fails with weight
`clusterBound (vol m m' T) 20 (m + 1) p`.

## Restrictions

The merged patch is the grown patch: no split is needed, since the merge of a patch with a
fresh region already is a larger patch (the rectangle of the first merge is grown again by the
second). The merge with fresh qubits is the merge with a fresh `|0̄⟩` (or `|+̄⟩`) patch whose
preparation rounds are the merge rounds. Phenomenological noise as in
`FTQCLean.FT.CodeGrowthStep`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
§17.3.3 ("Lattice Merging"), §17.3.4 ("Magic State Injection", Protocol 17.7).
-/

open Finset Matrix
open Toric.Extraction (bitSign sign_add)
open LatticeSurgery.Seam.Persistent (shift)
open ZFrame (zph xMeas)

namespace SurfaceGrowth

open CodeGrowth

/-! ### Rectangular patches -/

/-- The qubits of the `a × b` rectangular patch `hgp (rep a) (rep b)`. -/
abbrev RQ (a b : ℕ) : Type := (Fin (a + 1) × Fin (b + 1)) ⊕ (Fin a × Fin b)

/-- Its `X` checks. -/
abbrev RX (a b : ℕ) : Type := Fin a × Fin (b + 1)

/-- Its `Z` checks. -/
abbrev RZ (a b : ℕ) : Type := Fin (a + 1) × Fin b

/-- The `X`-check matrix of the rectangular patch. -/
abbrev HX (a b : ℕ) : Matrix (RX a b) (RQ a b) F2 := hgpHX (openRepCheck a) (openRepCheck b)

/-- The `Z`-check matrix of the rectangular patch. -/
abbrev HZ (a b : ℕ) : Matrix (RZ a b) (RQ a b) F2 := hgpHZ (openRepCheck a) (openRepCheck b)

/-- The logical `X̄`: the row `j₁ = 0` (length `b + 1`). -/
def xL (a b : ℕ) : RQ a b → F2 := Sum.elim (fun p => if p.1.val = 0 then 1 else 0) 0

/-- The logical `Z̄`: the column `j₂ = 0` (length `a + 1`). -/
def zL (a b : ℕ) : RQ a b → F2 := Sum.elim (fun p => if p.2.val = 0 then 1 else 0) 0

theorem openRepCheck_apply (m : ℕ) (i : Fin m) (j : Fin (m + 1)) :
    openRepCheck m i j = if j.val = i.val ∨ j.val = i.val + 1 then 1 else 0 := rfl

theorem sum_openRepCheck_row (m : ℕ) (i : Fin m) : ∑ j, openRepCheck m i j = 0 := by
  have h := openRepCheck_mulVec_apply m (fun _ => 1) i
  simp only [Matrix.mulVec, dotProduct, mul_one] at h
  rw [h]
  rfl

theorem HZ_xL (a b : ℕ) : HZ a b *ᵥ xL a b = 0 := by
  funext ⟨j₁, i₂⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, xL, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, Fintype.sum_prod_type,
    hgpHZ_apply_inl, mul_ite, mul_one]
  rw [Finset.sum_eq_single j₁ (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
  simp only [↓reduceIte]
  split_ifs
  · exact sum_openRepCheck_row b i₂
  · simp

theorem HX_zL (a b : ℕ) : HX a b *ᵥ zL a b = 0 := by
  funext ⟨c, j₂⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, zL, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, Fintype.sum_prod_type,
    hgpHX_apply_inl, mul_ite, mul_one]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single j₂ (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
  simp only [↓reduceIte]
  split_ifs
  · exact sum_openRepCheck_row a c
  · simp

theorem xL_zL (a b : ℕ) : xL a b ⬝ᵥ zL a b = 1 := by
  simp only [dotProduct, Fintype.sum_sum_type, xL, zL, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, Fintype.sum_prod_type, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_eq_single 0 (fun j _ hj => by
    have : j.val ≠ 0 := fun h => hj (Fin.ext h)
    simp [this]) (by simp)]
  rw [Finset.sum_eq_single 0 (fun j _ hj => by
    have : j.val ≠ 0 := fun h => hj (Fin.ext h)
    simp [this]) (by simp)]
  simp

theorem numLogical_rect (a b : ℕ) :
    (CSSCode.ofCheck (HX a b) (HZ a b) (hgpHX_mul_hgpHZ_transpose _ _)).toStabCode.numLogical =
      1 := by
  have h := CSSCode.numLogical_hgp (openRepCheck a) (openRepCheck b)
  rw [finrank_ofCheck_openRepCheck, finrank_ofCheck_openRepCheck_transpose,
    finrank_ofCheck_openRepCheck] at h
  simpa [CSSCode.hgp] using h

/-- **The `a × b` rectangular surface-code patch** as a one-qubit CSS code. -/
noncomputable def rect (a b : ℕ) : Code (RQ a b) (RX a b) (RZ a b) :=
  Code.ofCheck (HX a b) (HZ a b) (xL a b) (zL a b) (hgpHX_mul_hgpHZ_transpose _ _) (HZ_xL a b)
    (HX_zL a b) (xL_zL a b) (numLogical_rect a b)

@[simp] theorem rect_HX (a b : ℕ) : (rect a b).HX = HX a b := rfl
@[simp] theorem rect_HZ (a b : ℕ) : (rect a b).HZ = HZ a b := rfl
@[simp] theorem rect_xL (a b : ℕ) : (rect a b).xL = xL a b := rfl
@[simp] theorem rect_zL (a b : ℕ) : (rect a b).zL = zL a b := rfl

/-- **`X` errors on the rectangle**: an `X` error invisible to the `Z` checks and lighter than
`b + 1` commutes with `Z̄`. -/
theorem protX (a b : ℕ) (v : RQ a b → F2) (hv : HZ a b *ᵥ v = 0) (hw : hammingNorm v < b + 1) :
    zL a b ⬝ᵥ v = 0 := by
  have hd : (CSSCode.hgp (openRepCheck a) (openRepCheck b)).XDistGE (b + 1) := by
    rw [← CSSCode.le_xDistance_iff]
    have hlb := CSSCode.min_minDist_le_xDistance_hgp (openRepCheck a) (openRepCheck b)
    rw [minDist_ofCheck_openRepCheck, ofCheck_openRepCheck_transpose_eq_bot,
      LinearCode.minDist_bot, min_top_right] at hlb
    exact hlb
  rw [CSSCode.hgp, CSSCode.xDistGE_ofCheck_iff] at hd
  obtain ⟨g, hg⟩ := LinearCode.mem_ofGenerator.mp (hd v hv hw)
  rw [← hg, ← Matrix.mulVec_transpose, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    HX_zL, zero_dotProduct]

/-- **`Z` errors on the rectangle**: a `Z` error invisible to the `X` checks and lighter than
`a + 1` commutes with `X̄`. -/
theorem protZ (a b : ℕ) (v : RQ a b → F2) (hv : HX a b *ᵥ v = 0) (hw : hammingNorm v < a + 1) :
    xL a b ⬝ᵥ v = 0 := by
  have hd : (CSSCode.hgp (openRepCheck a) (openRepCheck b)).ZDistGE (a + 1) := by
    rw [← CSSCode.le_zDistance_iff, CSSCode.zDistance_hgp_eq_xDistance_swap]
    have hlb := CSSCode.min_minDist_le_xDistance_hgp (openRepCheck b) (openRepCheck a)
    rw [minDist_ofCheck_openRepCheck, ofCheck_openRepCheck_transpose_eq_bot,
      LinearCode.minDist_bot, min_top_right] at hlb
    exact hlb
  rw [CSSCode.hgp, CSSCode.zDistGE_ofCheck_iff] at hd
  obtain ⟨g, hg⟩ := LinearCode.mem_ofGenerator.mp (hd v hv hw)
  rw [← hg, ← Matrix.mulVec_transpose, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    HZ_xL, zero_dotProduct]

/-! ### Two helper facts -/

theorem hammingNorm_comp_le {α β : Type*} [Fintype α] [Fintype β] (e : α ↪ β) (x : β → F2) :
    hammingNorm (x ∘ e) ≤ hammingNorm x := by
  classical
  unfold hammingNorm
  calc #(univ.filter fun f => (x ∘ e) f ≠ 0)
      = #((univ.filter fun f => (x ∘ e) f ≠ 0).map e) := (card_map _).symm
    _ ≤ #(univ.filter fun s => x s ≠ 0) := by
        apply card_le_card
        intro s hs
        obtain ⟨f, hf, rfl⟩ := mem_map.mp hs
        simpa using hf

/-- The dot product with a vector vanishing on the new qubits is read on the old ones. -/
theorem dot_restrict {Q P : Type} [Fintype Q] [Fintype P] (ι : Q ↪ P)
    (v x : P → F2) (hv : ∀ p, IsNew ι p → v p = 0) : v ⬝ᵥ x = (v ∘ ι) ⬝ᵥ (x ∘ ι) := by
  classical
  rw [sum_split ι v x, Finset.sum_eq_zero fun p hp => by
    rw [hv p (Finset.mem_filter.mp hp).2, zero_mul], add_zero]

/-- A telescoping sum: the prefix sums of `f` from `a` on. -/
theorem prefix_succ {n : ℕ} (a : ℕ) (f : Fin n → F2) (k : Fin n) :
    ∑ c ∈ univ.filter (fun c : Fin n => a ≤ c.val ∧ c.val < k.val + 1), f c =
      ∑ c ∈ univ.filter (fun c : Fin n => a ≤ c.val ∧ c.val < k.val), f c +
        if a ≤ k.val then f k else 0 := by
  have e : (if a ≤ k.val then f k else 0) =
      ∑ c, if k = c then (if a ≤ c.val then f c else 0) else 0 := by
    rw [Finset.sum_ite_eq]
    simp
  rw [e, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : k = c
  · subst hc
    by_cases h1 : a ≤ k.val <;> simp [h1]
  · have : c.val ≠ k.val := fun h => hc (Fin.ext h.symm)
    simp only [hc, ↓reduceIte, add_zero]
    by_cases h1 : a ≤ c.val ∧ c.val < k.val
    · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, by omega⟩]
    · rw [ite_eq_right h1, ite_eq_right (by omega)]

theorem HX_mulVec_inl {a b : ℕ} (v : RQ a b → F2) (hv : ∀ q, v (.inr q) = 0) (c : Fin a)
    (j₂ : Fin (b + 1)) :
    (HX a b *ᵥ v) (c, j₂) = (openRepCheck a *ᵥ fun j₁ => v (.inl (j₁, j₂))) c := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    hgpHX_apply_inl, hv, mul_zero, Finset.sum_const_zero, add_zero, ite_mul,
    zero_mul]
  refine Finset.sum_congr rfl fun j₁ _ => ?_
  rw [Finset.sum_ite_eq]
  simp

theorem HZ_mulVec_inl {a b : ℕ} (v : RQ a b → F2) (hv : ∀ q, v (.inr q) = 0) (j₁ : Fin (a + 1))
    (i₂ : Fin b) :
    (HZ a b *ᵥ v) (j₁, i₂) = (openRepCheck b *ᵥ fun j₂ => v (.inl (j₁, j₂))) i₂ := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    hgpHZ_apply_inl, hv, mul_zero, Finset.sum_const_zero, add_zero, ite_mul,
    zero_mul]
  rw [Finset.sum_eq_single j₁ (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  simp

/-! ### Growth along the first coordinate, with `|0⟩` ancillas -/

section Rows

variable {a a' b : ℕ}

/-- The `a × b` patch inside the `a' × b` patch (`a ≤ a'`). -/
def emb₁ (h : a ≤ a') : RQ a b ↪ RQ a' b where
  toFun := Sum.map (fun p => (Fin.castLE (by omega) p.1, p.2)) (fun p => (Fin.castLE h p.1, p.2))
  inj' := by
    rintro (⟨x, y⟩ | ⟨x, y⟩) (⟨x', y'⟩ | ⟨x', y'⟩) hxy <;>
      simp_all [Fin.ext_iff, Prod.ext_iff]

@[simp] theorem emb₁_inl (h : a ≤ a') (x : Fin (a + 1)) (y : Fin (b + 1)) :
    emb₁ h (.inl (x, y)) = .inl (Fin.castLE (by omega) x, y) := rfl

@[simp] theorem emb₁_inr (h : a ≤ a') (x : Fin a) (y : Fin b) :
    emb₁ h (.inr (x, y)) = .inr (Fin.castLE h x, y) := rfl

theorem isNew₁_inl (h : a ≤ a') (j₁ : Fin (a' + 1)) (j₂ : Fin (b + 1)) :
    IsNew (emb₁ h) (.inl (j₁, j₂)) ↔ a < j₁.val := by
  constructor
  · intro hn
    by_contra hc
    exact hn (.inl (⟨j₁.val, by omega⟩, j₂)) (by simp)
  · rintro hc (⟨x, y⟩ | ⟨x, y⟩) hq <;> simp [Fin.ext_iff] at hq
    omega

theorem isNew₁_inr (h : a ≤ a') (i₁ : Fin a') (i₂ : Fin b) :
    IsNew (emb₁ h) (.inr (i₁, i₂)) ↔ a ≤ i₁.val := by
  constructor
  · intro hn
    by_contra hc
    exact hn (.inr (⟨i₁.val, by omega⟩, i₂)) (by simp)
  · rintro hc (⟨x, y⟩ | ⟨x, y⟩) hq <;> simp [Fin.ext_iff] at hq
    omega

/-- An old `X` check of the grown patch is the `X` check of the small patch. -/
theorem HX_emb₁ (h : a ≤ a') (c : Fin a') (j₂ : Fin (b + 1)) (hc : c.val < a)
    (q : RQ a b) : HX a' b (c, j₂) (emb₁ h q) = HX a b (⟨c.val, hc⟩, j₂) q := by
  rcases q with ⟨x, y⟩ | ⟨x, y⟩ <;>
    simp [openRepCheck_apply, Fin.ext_iff, eq_comm]

theorem HX_new₁ (h : a ≤ a') (c : Fin a') (j₂ : Fin (b + 1)) (hc : c.val < a) (p : RQ a' b)
    (hp : IsNew (emb₁ h) p) : HX a' b (c, j₂) p = 0 := by
  rcases p with ⟨x, y⟩ | ⟨x, y⟩
  · rw [isNew₁_inl] at hp
    simp only [hgpHX_apply_inl, openRepCheck_apply]
    split_ifs <;> first | rfl | omega
  · rw [isNew₁_inr] at hp
    simp only [hgpHX_apply_inr]
    split_ifs with h1
    · subst h1; omega
    · rfl

/-- A `Z` check of the grown patch read on the small patch: the `Z` check of the small patch
(rows `≤ a`) or nothing (the new rows). -/
theorem HZ_emb₁ (h : a ≤ a') (j₁ : Fin (a' + 1)) (i₂ : Fin b) (q : RQ a b) :
    HZ a' b (j₁, i₂) (emb₁ h q) =
      if hj : j₁.val ≤ a then HZ a b (⟨j₁.val, by omega⟩, i₂) q else 0 := by
  rcases q with ⟨x, y⟩ | ⟨x, y⟩ <;> have := x.isLt <;> by_cases hj : j₁.val ≤ a
  · rw [dite_eq_left hj]
    simp [openRepCheck_apply, Fin.ext_iff, eq_comm]
  · rw [dite_eq_right hj]
    simp only [emb₁_inl, hgpHZ_apply_inl, Fin.ext_iff, Fin.val_castLE]
    split_ifs <;> first | rfl | omega
  · rw [dite_eq_left hj]
    simp [openRepCheck_apply, Fin.ext_iff]
  · rw [dite_eq_right hj]
    simp only [emb₁_inr, hgpHZ_apply_inr, openRepCheck_apply, Fin.val_castLE]
    split_ifs <;> first | rfl | omega

theorem xL_new₁ (h : a ≤ a') (p : RQ a' b) (hp : IsNew (emb₁ h) p) : xL a' b p = 0 := by
  rcases p with ⟨x, y⟩ | ⟨x, y⟩
  · rw [isNew₁_inl] at hp
    change (if x.val = 0 then (1 : F2) else 0) = 0
    rw [ite_eq_right (by omega)]
  · rfl

theorem xL_emb₁ (h : a ≤ a') : xL a' b ∘ emb₁ h = xL a b := by
  funext q
  rcases q with ⟨x, y⟩ | ⟨x, y⟩
  · change (if (Fin.castLE (by omega) x : Fin (a' + 1)).val = 0 then (1 : F2) else 0) =
      if x.val = 0 then 1 else 0
    rw [Fin.val_castLE]
  · rfl

theorem zL_emb₁ (h : a ≤ a') : zL a' b ∘ emb₁ h = zL a b := by
  funext q
  rcases q with ⟨x, y⟩ | ⟨x, y⟩ <;> simp [zL]

/-- **The gauge operators of the merge along the first coordinate**: `Z` on the new qubits
`(j₁, j₂)`, `j₁ > a`, of the prefix sums of the outcomes of the new `X` checks of column `j₂`.
They flip exactly the new `X` checks with outcome `1`. -/
def gauge₁ (a : ℕ) {a' b : ℕ} (s : RX a' b → F2) : RQ a' b → F2 :=
  Sum.elim (fun p => ∑ c ∈ univ.filter (fun c : Fin a' => a ≤ c.val ∧ c.val < p.1.val),
    s (c, p.2)) 0

theorem gauge₁_syn (s : RX a' b → F2) (hs : ∀ c : RX a' b, decide (c.1.val < a) = true → s c = 0) :
    HX a' b *ᵥ gauge₁ a s = s := by
  funext ⟨c, j₂⟩
  rw [HX_mulVec_inl _ (fun _ => rfl), openRepCheck_mulVec_apply]
  simp only [gauge₁, Sum.elim_inl, Fin.val_castSucc, Fin.val_succ]
  rw [prefix_succ, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  split_ifs with hc
  · rfl
  · exact (hs (c, j₂) (by simp; omega)).symm

theorem gauge₁_emb (h : a ≤ a') (s : RX a' b → F2) : gauge₁ a s ∘ emb₁ h = 0 := by
  funext q
  rcases q with ⟨x, y⟩ | ⟨x, y⟩
  · simp only [Function.comp_apply, emb₁_inl, gauge₁, Sum.elim_inl, Fin.val_castLE,
      Pi.zero_apply]
    refine Finset.sum_eq_zero fun c hc => ?_
    have := (Finset.mem_filter.mp hc).2
    have := x.isLt
    omega
  · rfl

theorem gauge₁_new (h : a ≤ a') (s : RX a' b → F2) (p : RQ a' b) (hp : ¬ IsNew (emb₁ h) p) :
    gauge₁ a s p = 0 := by
  simp only [IsNew, not_forall, not_not] at hp
  obtain ⟨q, rfl⟩ := hp
  exact congrFun (gauge₁_emb h s) q

/-- **The merge of the `a × b` patch with `|0⟩` qubits into the `a' × b` patch** (growth along
the first coordinate) as a growth step: the grown code is the `a' × b` rectangle, the input is
the small patch with the new qubits in `|0⟩`, every `Z` check is old (deterministic) and the
`X` checks of rows `≥ a` are new (random). -/
noncomputable def grow₁ (h : a ≤ a') : Growth (RQ a' b) (RX a' b) (RZ a' b) where
  toCode := rect a' b
  Sin := (rect a b).space.map (prep (emb₁ h) false).mulVecLin
  oldX c := decide (c.1.val < a)
  oldZ _ := true
  fixX c hc ψ hψ := by
    obtain ⟨φ, hφ, rfl⟩ := Submodule.mem_map.mp hψ
    have hc' : c.1.val < a := by simpa using hc
    rw [Matrix.mulVecLin_apply, rect_HX, shift_prep _ _ _ (Or.inr fun p hp =>
      HX_new₁ h c.1 c.2 hc' p hp)]
    have e : HX a' b c ∘ emb₁ h = (rect a b).HX (⟨c.1.val, hc'⟩, c.2) := by
      funext q
      exact HX_emb₁ h c.1 c.2 hc' q
    rw [e, (rect a b).shift_row_mulVec hφ]
  fixZ c _ ψ hψ := by
    obtain ⟨φ, hφ, rfl⟩ := Submodule.mem_map.mp hψ
    rw [Matrix.mulVecLin_apply, rect_HZ, zph_prep _ _ _ (Or.inl rfl)]
    by_cases hj : c.1.val ≤ a
    · have e : HZ a' b c ∘ emb₁ h = (rect a b).HZ (⟨c.1.val, by omega⟩, c.2) := by
        funext q
        rw [Function.comp_apply, HZ_emb₁, dite_eq_left hj]
        rfl
      rw [e, (rect a b).zph_row_mulVec hφ]
    · have e : HZ a' b c ∘ emb₁ h = 0 := by
        funext q
        rw [Function.comp_apply, HZ_emb₁, dite_eq_right hj]
        rfl
      rw [e, ZFrame.zph_zero, Matrix.one_mulVec]
  gX := gauge₁ a
  gX_syn := gauge₁_syn
  gX_fix s ψ hψ := by
    obtain ⟨φ, hφ, rfl⟩ := Submodule.mem_map.mp hψ
    rw [Matrix.mulVecLin_apply, zph_prep _ _ _ (Or.inl rfl), gauge₁_emb, ZFrame.zph_zero,
      Matrix.one_mulVec]
  gX_xL s := by
    rw [rect_xL, dot_restrict (emb₁ h) _ _ (xL_new₁ h), gauge₁_emb, dotProduct_zero]
  gZ _ := 0
  gZ_syn s hs := by
    funext c
    rw [Matrix.mulVec_zero]
    exact (hs c rfl).symm
  gZ_fix _ ψ _ := by rw [ZFrame.shift_zero', Matrix.one_mulVec]
  gZ_zL _ := dotProduct_zero _

/-- The preparation of the new qubits maps the small patch into the input of `grow₁`. -/
theorem prep₁_mem (h : a ≤ a') {φ : (RQ a b → F2) → ℂ} (hφ : φ ∈ (rect a b).space) :
    prep (emb₁ h) false *ᵥ φ ∈ (grow₁ (b := b) h).Sin :=
  Submodule.mem_map_of_mem hφ

theorem shift_xL_prep₁ (h : a ≤ a') (φ : (RQ a b → F2) → ℂ) :
    shift (xL a' b) *ᵥ (prep (emb₁ h) false *ᵥ φ) =
      prep (emb₁ h) false *ᵥ (shift (xL a b) *ᵥ φ) := by
  rw [shift_prep _ _ _ (Or.inr (xL_new₁ h)), xL_emb₁]

theorem zph_zL_prep₁ (h : a ≤ a') (φ : (RQ a b → F2) → ℂ) :
    zph (zL a' b) *ᵥ (prep (emb₁ h) false *ᵥ φ) =
      prep (emb₁ h) false *ᵥ (zph (zL a b) *ᵥ φ) := by
  rw [zph_prep _ _ _ (Or.inl rfl), zL_emb₁]

/-- The `X`-error decoding problem of `grow₁` has distance `b + 1`. -/
theorem grow₁_protX (h : a ≤ a') (v : RQ a' b → F2)
    (hv : ∀ c, (grow₁ (b := b) h).oldZ c = true → (HZ a' b *ᵥ v) c = 0)
    (hw : hammingNorm v < b + 1) : zL a' b ⬝ᵥ v = 0 :=
  protX a' b v (funext fun c => hv c rfl) hw

/-- The `Z`-error decoding problem of `grow₁` has distance `a + 1`: its old checks are those of
the small patch. -/
theorem grow₁_protZ (h : a ≤ a') (v : RQ a' b → F2)
    (hv : ∀ c, (grow₁ (b := b) h).oldX c = true → (HX a' b *ᵥ v) c = 0)
    (hw : hammingNorm v < a + 1) : xL a' b ⬝ᵥ v = 0 := by
  rw [dot_restrict (emb₁ h) _ _ (xL_new₁ h), xL_emb₁]
  refine protZ a b (v ∘ emb₁ h) ?_ ((hammingNorm_comp_le _ v).trans_lt hw)
  funext ⟨c, j₂⟩
  have h1 := hv (⟨c.val, by omega⟩, j₂) (decide_eq_true c.isLt)
  change HX a' b (⟨c.val, by omega⟩, j₂) ⬝ᵥ v = 0 at h1
  rw [dot_restrict (emb₁ h) _ _ (HX_new₁ h ⟨c.val, by omega⟩ j₂ c.isLt)] at h1
  rw [Pi.zero_apply, ← h1]
  change HX a b (c, j₂) ⬝ᵥ (v ∘ emb₁ h) = _
  congr 1
  funext q
  exact (HX_emb₁ h ⟨c.val, by omega⟩ j₂ c.isLt q).symm

end Rows

/-! ### Growth along the second coordinate, with `|+⟩` ancillas -/

section Cols

variable {a b b' : ℕ}

/-- The `a × b` patch inside the `a × b'` patch (`b ≤ b'`). -/
def emb₂ (h : b ≤ b') : RQ a b ↪ RQ a b' where
  toFun := Sum.map (fun p => (p.1, Fin.castLE (by omega) p.2)) (fun p => (p.1, Fin.castLE h p.2))
  inj' := by
    rintro (⟨x, y⟩ | ⟨x, y⟩) (⟨x', y'⟩ | ⟨x', y'⟩) hxy <;>
      simp_all [Fin.ext_iff, Prod.ext_iff]

@[simp] theorem emb₂_inl (h : b ≤ b') (x : Fin (a + 1)) (y : Fin (b + 1)) :
    emb₂ h (.inl (x, y)) = .inl (x, Fin.castLE (by omega) y) := rfl

@[simp] theorem emb₂_inr (h : b ≤ b') (x : Fin a) (y : Fin b) :
    emb₂ h (.inr (x, y)) = .inr (x, Fin.castLE h y) := rfl

theorem isNew₂_inl (h : b ≤ b') (j₁ : Fin (a + 1)) (j₂ : Fin (b' + 1)) :
    IsNew (emb₂ h) (.inl (j₁, j₂)) ↔ b < j₂.val := by
  constructor
  · intro hn
    by_contra hc
    exact hn (.inl (j₁, ⟨j₂.val, by omega⟩)) (by simp)
  · rintro hc (⟨x, y⟩ | ⟨x, y⟩) hq <;> simp [Fin.ext_iff] at hq
    omega

theorem isNew₂_inr (h : b ≤ b') (i₁ : Fin a) (i₂ : Fin b') :
    IsNew (emb₂ h) (.inr (i₁, i₂)) ↔ b ≤ i₂.val := by
  constructor
  · intro hn
    by_contra hc
    exact hn (.inr (i₁, ⟨i₂.val, by omega⟩)) (by simp)
  · rintro hc (⟨x, y⟩ | ⟨x, y⟩) hq <;> simp [Fin.ext_iff] at hq
    omega

/-- An old `Z` check of the grown patch is the `Z` check of the small patch. -/
theorem HZ_emb₂ (h : b ≤ b') (j₁ : Fin (a + 1)) (i₂ : Fin b') (hi : i₂.val < b)
    (q : RQ a b) : HZ a b' (j₁, i₂) (emb₂ h q) = HZ a b (j₁, ⟨i₂.val, hi⟩) q := by
  rcases q with ⟨x, y⟩ | ⟨x, y⟩ <;>
    simp [openRepCheck_apply, Fin.ext_iff, eq_comm]

theorem HZ_new₂ (h : b ≤ b') (j₁ : Fin (a + 1)) (i₂ : Fin b') (hi : i₂.val < b) (p : RQ a b')
    (hp : IsNew (emb₂ h) p) : HZ a b' (j₁, i₂) p = 0 := by
  rcases p with ⟨x, y⟩ | ⟨x, y⟩
  · rw [isNew₂_inl] at hp
    simp only [hgpHZ_apply_inl, openRepCheck_apply]
    split_ifs <;> first | rfl | omega
  · rw [isNew₂_inr] at hp
    simp only [hgpHZ_apply_inr]
    split_ifs with h1
    · subst h1; omega
    · rfl

/-- An `X` check of the grown patch read on the small patch: the `X` check of the small patch
(columns `≤ b`) or nothing (the new columns). -/
theorem HX_emb₂ (h : b ≤ b') (c : Fin a) (j₂ : Fin (b' + 1)) (q : RQ a b) :
    HX a b' (c, j₂) (emb₂ h q) =
      if hj : j₂.val ≤ b then HX a b (c, ⟨j₂.val, by omega⟩) q else 0 := by
  rcases q with ⟨x, y⟩ | ⟨x, y⟩ <;> have := y.isLt <;> by_cases hj : j₂.val ≤ b
  · rw [dite_eq_left hj]
    simp [openRepCheck_apply, Fin.ext_iff, eq_comm]
  · rw [dite_eq_right hj]
    simp only [emb₂_inl, hgpHX_apply_inl, Fin.ext_iff, Fin.val_castLE]
    split_ifs <;> first | rfl | omega
  · rw [dite_eq_left hj]
    simp [openRepCheck_apply, Fin.ext_iff]
  · rw [dite_eq_right hj]
    simp only [emb₂_inr, hgpHX_apply_inr, openRepCheck_apply, Fin.val_castLE]
    split_ifs <;> first | rfl | omega

theorem zL_new₂ (h : b ≤ b') (p : RQ a b') (hp : IsNew (emb₂ h) p) : zL a b' p = 0 := by
  rcases p with ⟨x, y⟩ | ⟨x, y⟩
  · rw [isNew₂_inl] at hp
    change (if y.val = 0 then (1 : F2) else 0) = 0
    rw [ite_eq_right (by omega)]
  · rfl

theorem xL_emb₂ (h : b ≤ b') : xL a b' ∘ emb₂ h = xL a b := by
  funext q
  rcases q with ⟨x, y⟩ | ⟨x, y⟩ <;> rfl

theorem zL_emb₂ (h : b ≤ b') : zL a b' ∘ emb₂ h = zL a b := by
  funext q
  rcases q with ⟨x, y⟩ | ⟨x, y⟩
  · change (if (Fin.castLE (by omega) y : Fin (b' + 1)).val = 0 then (1 : F2) else 0) =
      if y.val = 0 then 1 else 0
    rw [Fin.val_castLE]
  · rfl

/-- **The gauge operators of the merge along the second coordinate**: `X` on the new qubits
`(j₁, j₂)`, `j₂ > b`, of the prefix sums of the outcomes of the new `Z` checks of row `j₁`. -/
def gauge₂ (b : ℕ) {a b' : ℕ} (s : RZ a b' → F2) : RQ a b' → F2 :=
  Sum.elim (fun p => ∑ i ∈ univ.filter (fun i : Fin b' => b ≤ i.val ∧ i.val < p.2.val),
    s (p.1, i)) 0

theorem gauge₂_syn (s : RZ a b' → F2) (hs : ∀ c : RZ a b', decide (c.2.val < b) = true → s c = 0) :
    HZ a b' *ᵥ gauge₂ b s = s := by
  funext ⟨j₁, i₂⟩
  rw [HZ_mulVec_inl _ (fun _ => rfl), openRepCheck_mulVec_apply]
  simp only [gauge₂, Sum.elim_inl, Fin.val_castSucc, Fin.val_succ]
  rw [prefix_succ, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  split_ifs with hc
  · rfl
  · exact (hs (j₁, i₂) (by simp; omega)).symm

theorem gauge₂_emb (h : b ≤ b') (s : RZ a b' → F2) : gauge₂ b s ∘ emb₂ h = 0 := by
  funext q
  rcases q with ⟨x, y⟩ | ⟨x, y⟩
  · simp only [Function.comp_apply, emb₂_inl, gauge₂, Sum.elim_inl, Fin.val_castLE,
      Pi.zero_apply]
    refine Finset.sum_eq_zero fun c hc => ?_
    have := (Finset.mem_filter.mp hc).2
    have := y.isLt
    omega
  · rfl

/-- **The merge of the `a × b` patch with `|+⟩` qubits into the `a × b'` patch** (growth along
the second coordinate) as a growth step: every `X` check is old, the `Z` checks of columns `≥ b`
are new. -/
noncomputable def grow₂ (h : b ≤ b') : Growth (RQ a b') (RX a b') (RZ a b') where
  toCode := rect a b'
  Sin := (rect a b).space.map (prep (emb₂ h) true).mulVecLin
  oldX _ := true
  oldZ c := decide (c.2.val < b)
  fixX c _ ψ hψ := by
    obtain ⟨φ, hφ, rfl⟩ := Submodule.mem_map.mp hψ
    rw [Matrix.mulVecLin_apply, rect_HX, shift_prep _ _ _ (Or.inl rfl)]
    by_cases hj : c.2.val ≤ b
    · have e : HX a b' c ∘ emb₂ h = (rect a b).HX (c.1, ⟨c.2.val, by omega⟩) := by
        funext q
        rw [Function.comp_apply, HX_emb₂, dite_eq_left hj]
        rfl
      rw [e, (rect a b).shift_row_mulVec hφ]
    · have e : HX a b' c ∘ emb₂ h = 0 := by
        funext q
        rw [Function.comp_apply, HX_emb₂, dite_eq_right hj]
        rfl
      rw [e, ZFrame.shift_zero', Matrix.one_mulVec]
  fixZ c hc ψ hψ := by
    obtain ⟨φ, hφ, rfl⟩ := Submodule.mem_map.mp hψ
    have hc' : c.2.val < b := by simpa using hc
    rw [Matrix.mulVecLin_apply, rect_HZ, zph_prep _ _ _ (Or.inr fun p hp =>
      HZ_new₂ h c.1 c.2 hc' p hp)]
    have e : HZ a b' c ∘ emb₂ h = (rect a b).HZ (c.1, ⟨c.2.val, hc'⟩) := by
      funext q
      exact HZ_emb₂ h c.1 c.2 hc' q
    rw [e, (rect a b).zph_row_mulVec hφ]
  gX _ := 0
  gX_syn s hs := by
    funext c
    rw [Matrix.mulVec_zero]
    exact (hs c rfl).symm
  gX_fix _ ψ _ := by rw [ZFrame.zph_zero, Matrix.one_mulVec]
  gX_xL _ := dotProduct_zero _
  gZ := gauge₂ b
  gZ_syn := gauge₂_syn
  gZ_fix s ψ hψ := by
    obtain ⟨φ, hφ, rfl⟩ := Submodule.mem_map.mp hψ
    rw [Matrix.mulVecLin_apply, shift_prep _ _ _ (Or.inl rfl), gauge₂_emb, ZFrame.shift_zero',
      Matrix.one_mulVec]
  gZ_zL s := by
    rw [rect_zL, dot_restrict (emb₂ h) _ _ (zL_new₂ h), gauge₂_emb, dotProduct_zero]

/-- The preparation of the new qubits maps the small patch into the input of `grow₂`. -/
theorem prep₂_mem (h : b ≤ b') {φ : (RQ a b → F2) → ℂ} (hφ : φ ∈ (rect a b).space) :
    prep (emb₂ h) true *ᵥ φ ∈ (grow₂ (a := a) h).Sin :=
  Submodule.mem_map_of_mem hφ

theorem shift_xL_prep₂ (h : b ≤ b') (φ : (RQ a b → F2) → ℂ) :
    shift (xL a b') *ᵥ (prep (emb₂ h) true *ᵥ φ) =
      prep (emb₂ h) true *ᵥ (shift (xL a b) *ᵥ φ) := by
  rw [shift_prep _ _ _ (Or.inl rfl), xL_emb₂]

theorem zph_zL_prep₂ (h : b ≤ b') (φ : (RQ a b → F2) → ℂ) :
    zph (zL a b') *ᵥ (prep (emb₂ h) true *ᵥ φ) =
      prep (emb₂ h) true *ᵥ (zph (zL a b) *ᵥ φ) := by
  rw [zph_prep _ _ _ (Or.inr (zL_new₂ h)), zL_emb₂]

/-- The `Z`-error decoding problem of `grow₂` has distance `a + 1`. -/
theorem grow₂_protZ (h : b ≤ b') (v : RQ a b' → F2)
    (hv : ∀ c, (grow₂ (a := a) h).oldX c = true → (HX a b' *ᵥ v) c = 0)
    (hw : hammingNorm v < a + 1) : xL a b' ⬝ᵥ v = 0 :=
  protZ a b' v (funext fun c => hv c rfl) hw

/-- The `X`-error decoding problem of `grow₂` has distance `b + 1`: its old checks are those of
the small patch. -/
theorem grow₂_protX (h : b ≤ b') (v : RQ a b' → F2)
    (hv : ∀ c, (grow₂ (a := a) h).oldZ c = true → (HZ a b' *ᵥ v) c = 0)
    (hw : hammingNorm v < b + 1) : zL a b' ⬝ᵥ v = 0 := by
  rw [dot_restrict (emb₂ h) _ _ (zL_new₂ h), zL_emb₂]
  refine protX a b (v ∘ emb₂ h) ?_ ((hammingNorm_comp_le _ v).trans_lt hw)
  funext ⟨j₁, i₂⟩
  have h1 := hv (j₁, ⟨i₂.val, by omega⟩) (decide_eq_true i₂.isLt)
  change HZ a b' (j₁, ⟨i₂.val, by omega⟩) ⬝ᵥ v = 0 at h1
  rw [dot_restrict (emb₂ h) _ _ (HZ_new₂ h j₁ ⟨i₂.val, by omega⟩ i₂.isLt)] at h1
  rw [Pi.zero_apply, ← h1]
  change HZ a b (j₁, i₂) ⬝ᵥ (v ∘ emb₂ h) = _
  congr 1
  funext q
  exact (HZ_emb₂ h j₁ ⟨i₂.val, by omega⟩ i₂.isLt q).symm

end Cols

/-! ### The merges measure `X̄ X̄` and `Z̄ Z̄` -/

/-- A telescoping sum over the checks of a repetition code from position `a` on. -/
theorem telescope : ∀ (n a : ℕ) (_ : a ≤ n) (g : Fin (n + 1) → F2),
    ∑ c ∈ univ.filter (fun c : Fin n => a ≤ c.val), (g c.castSucc + g c.succ) =
      g ⟨a, by omega⟩ + g (Fin.last n)
  | 0, a, ha, g => by
    obtain rfl : a = 0 := by omega
    simp [CharTwo.add_self_eq_zero]
  | n + 1, a, ha, g => by
    by_cases han : a = n + 1
    · subst han
      rw [Finset.filter_false_of_mem fun c _ => by omega, Finset.sum_empty]
      exact (CharTwo.add_self_eq_zero _).symm
    · have ih := telescope n a (by omega) (g ∘ Fin.castSucc)
      rw [Finset.sum_filter, Fin.sum_univ_castSucc, ← Finset.sum_filter]
      simp only [Fin.val_castSucc, Fin.val_last, Function.comp_apply] at ih ⊢
      have e : ∀ c : Fin n, c.castSucc.succ = c.succ.castSucc := fun c => rfl
      simp only [e]
      rw [ih, ite_eq_left (by omega)]
      rw [show (Fin.last n).succ = Fin.last (n + 1) from rfl]
      rw [add_assoc, ← add_assoc (g (Fin.last n).castSucc), CharTwo.add_self_eq_zero, zero_add]
      rfl

/-- The row `j` of the rectangular patch: a representative of `X̄`. -/
def xRow {a b : ℕ} (j : Fin (a + 1)) : RQ a b → F2 :=
  Sum.elim (fun p => if p.1 = j then 1 else 0) 0

/-- The column `j` of the rectangular patch: a representative of `Z̄`. -/
def zCol {a b : ℕ} (j : Fin (b + 1)) : RQ a b → F2 :=
  Sum.elim (fun p => if p.2 = j then 1 else 0) 0

theorem HZ_xRow (a b : ℕ) (j : Fin (a + 1)) : HZ a b *ᵥ xRow j = 0 := by
  funext ⟨j₁, i₂⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, xRow, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, Fintype.sum_prod_type,
    hgpHZ_apply_inl, mul_ite, mul_one]
  rw [Finset.sum_eq_single j₁ (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
  simp only [↓reduceIte]
  split_ifs
  · exact sum_openRepCheck_row b i₂
  · simp

theorem HX_zCol (a b : ℕ) (j : Fin (b + 1)) : HX a b *ᵥ zCol j = 0 := by
  funext ⟨c, j₂⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, zCol, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, Fintype.sum_prod_type,
    hgpHX_apply_inl, mul_ite, mul_one]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single j₂ (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
  simp only [↓reduceIte]
  split_ifs
  · exact sum_openRepCheck_row a c
  · simp

theorem openRepCheck_eq_add (m : ℕ) (c : Fin m) (j : Fin (m + 1)) :
    openRepCheck m c j = (if j = c.castSucc then 1 else 0) + (if j = c.succ then 1 else 0) := by
  rw [openRepCheck_apply]
  by_cases h1 : j = c.castSucc
  · subst h1
    simp [Fin.ext_iff]
  · by_cases h2 : j = c.succ
    · subst h2
      simp [Fin.ext_iff]
    · have : ¬ (j.val = c.val ∨ j.val = c.val + 1) := by
        rintro (h | h)
        · exact h1 (Fin.ext h)
        · exact h2 (Fin.ext (by simpa using h))
      simp [h1, h2, this]

/-- **The first merge measures `X̄ X̄`.** The product of the new (random) `X` checks of `grow₁`,
those of rows `a ≤ c < a'`, is `X` on row `a` times `X` on row `a'`: the logical `X̄` of the
small patch (its last row) times the logical `X̄` of the fresh region (its last row). Both are
`X̄` representatives of the grown patch (`HZ_xRow`), so the merge measures `X̄ X̄`, whose
outcome is random on `|ψ̄⟩ ⊗ |0̄⟩` and fixed by the gauge operators. -/
theorem sum_new_HX {a a' b : ℕ} (h : a ≤ a') (q : RQ a' b) :
    ∑ c ∈ univ.filter (fun c : RX a' b => a ≤ c.1.val), HX a' b c q =
      xRow (⟨a, by omega⟩ : Fin (a' + 1)) q + xRow (Fin.last a') q := by
  rcases q with ⟨j₁, j₂⟩ | ⟨i₁, i₂⟩
  · rw [Finset.sum_filter, Fintype.sum_prod_type]
    simp only [hgpHX_apply_inl]
    have e : ∀ c : Fin a', (∑ y : Fin (b + 1), if a ≤ c.val then
        (if y = j₂ then openRepCheck a' c j₁ else 0) else 0) =
        if a ≤ c.val then (if j₁ = c.castSucc then (1 : F2) else 0) +
          (if j₁ = c.succ then 1 else 0) else 0 := by
      intro c
      by_cases hc : a ≤ c.val
      · simp only [hc, ↓reduceIte]
        rw [Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        exact openRepCheck_eq_add a' c j₁
      · simp [hc]
    simp only [e, ← Finset.sum_filter]
    rw [telescope a' a h (fun j => if j₁ = j then 1 else 0)]
    simp [xRow]
  · rw [Finset.sum_filter, Fintype.sum_prod_type]
    simp only [hgpHX_apply_inr, xRow, Sum.elim_inr, Pi.zero_apply, add_zero]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : a ≤ c.val
    · simp only [hc, ↓reduceIte]
      by_cases hci : c = i₁
      · simp only [hci, ↓reduceIte]
        exact sum_openRepCheck_row b i₂
      · simp [hci]
    · simp [hc]

/-- **The second merge measures `Z̄ Z̄`.** The product of the new (random) `Z` checks of `grow₂`,
those of columns `b ≤ i < b'`, is `Z` on column `b` (the logical `Z̄` of the small patch) times
`Z` on column `b'` (the logical `Z̄` of the fresh region); both are `Z̄` representatives of the
grown patch (`HX_zCol`). -/
theorem sum_new_HZ {a b b' : ℕ} (h : b ≤ b') (q : RQ a b') :
    ∑ c ∈ univ.filter (fun c : RZ a b' => b ≤ c.2.val), HZ a b' c q =
      zCol (⟨b, by omega⟩ : Fin (b' + 1)) q + zCol (Fin.last b') q := by
  rcases q with ⟨j₁, j₂⟩ | ⟨i₁, i₂⟩
  · rw [Finset.sum_filter, Fintype.sum_prod_type]
    simp only [hgpHZ_apply_inl]
    rw [Finset.sum_eq_single j₁ (fun x _ hx => by simp [hx]) (by simp)]
    simp only [↓reduceIte]
    have e : ∀ c : Fin b', (if b ≤ c.val then openRepCheck b' c j₂ else 0) =
        if b ≤ c.val then (if j₂ = c.castSucc then (1 : F2) else 0) +
          (if j₂ = c.succ then 1 else 0) else 0 := by
      intro c
      rw [openRepCheck_eq_add]
    simp only [e, ← Finset.sum_filter]
    rw [telescope b' b h (fun j => if j₂ = j then 1 else 0)]
    simp [zCol]
  · rw [Finset.sum_filter, Fintype.sum_prod_type]
    simp only [hgpHZ_apply_inr, zCol, Sum.elim_inr, Pi.zero_apply, add_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : b ≤ c.val
    · simp only [hc, ↓reduceIte]
      by_cases hci : c = i₂
      · simp only [hci, ↓reduceIte]
        exact sum_openRepCheck_row a i₁
      · simp [hci]
    · simp [hc]

/-! ### Check weights -/

theorem HX_rowWeightLe (a b : ℕ) : (HX a b).RowWeightLe 4 :=
  rowWeightLe_hgpHX (rowWeightLe_openRepCheck a) (colWeightLe_openRepCheck b)

theorem HX_colWeightLe (a b : ℕ) : (HX a b).ColWeightLe 2 :=
  colWeightLe_hgpHX (colWeightLe_openRepCheck a) (rowWeightLe_openRepCheck b)

theorem HZ_rowWeightLe (a b : ℕ) : (HZ a b).RowWeightLe 4 :=
  rowWeightLe_hgpHZ (colWeightLe_openRepCheck a) (rowWeightLe_openRepCheck b)

theorem HZ_colWeightLe (a b : ℕ) : (HZ a b).ColWeightLe 2 :=
  colWeightLe_hgpHZ (rowWeightLe_openRepCheck a) (colWeightLe_openRepCheck b)

/-! ### A growth stage: a square patch merged into a larger square -/

section Stage

variable {m m' T : ℕ}

/-- The first half of a stage: the `m × m` patch merged with `|0⟩` qubits into `m' × m`. -/
noncomputable abbrev G₁ (h : m ≤ m') : Growth (RQ m' m) (RX m' m) (RZ m' m) := grow₁ (b := m) h

/-- The second half of a stage: the `m' × m` patch merged with `|+⟩` qubits into `m' × m'`. -/
noncomputable abbrev G₂ (h : m ≤ m') : Growth (RQ m' m') (RX m' m') (RZ m' m') :=
  grow₂ (a := m') h

/-- **The data of a growth stage** from the `m × m` patch to the `m' × m'` patch: for each of the
two merges, `T + 1` noisy rounds with `X` faults (`locX`) and `Z` faults (`locZ`) on run `ω`,
the reports, the perfect readouts and two cluster-halving (e.g. minimum-weight) spacetime
decoders. -/
structure Stage (Ω : Type*) (m m' T : ℕ) (h : m ≤ m') where
  /-- The `X`-error decoder of the first merge. -/
  decX₁ : Decoder (prob (G₁ h).HZ (G₁ h).oldZ (G₁ h).zL T)
  /-- The `Z`-error decoder of the first merge. -/
  decZ₁ : Decoder (prob (G₁ h).HX (G₁ h).oldX (G₁ h).xL T)
  /-- The `X`-error decoder of the second merge. -/
  decX₂ : Decoder (prob (G₂ h).HZ (G₂ h).oldZ (G₂ h).zL T)
  /-- The `Z`-error decoder of the second merge. -/
  decZ₂ : Decoder (prob (G₂ h).HX (G₂ h).oldX (G₂ h).xL T)
  hX₁ : decX₁.IsClusterHalving
  hZ₁ : decZ₁.IsClusterHalving
  hX₂ : decX₂.IsClusterHalving
  hZ₂ : decZ₂.IsClusterHalving
  /-- The faulty `X` locations of the first merge. -/
  locX₁ : Ω → Finset (FrameDem.Fault (RQ m' m) (RZ m' m) T)
  /-- The faulty `Z` locations of the first merge. -/
  locZ₁ : Ω → Finset (FrameDem.Fault (RQ m' m) (RX m' m) T)
  /-- The faulty `X` locations of the second merge. -/
  locX₂ : Ω → Finset (FrameDem.Fault (RQ m' m') (RZ m' m') T)
  /-- The faulty `Z` locations of the second merge. -/
  locZ₂ : Ω → Finset (FrameDem.Fault (RQ m' m') (RX m' m') T)
  oZ₁ : Ω → Fin (T + 1) → RZ m' m → F2
  oX₁ : Ω → Fin (T + 1) → RX m' m → F2
  wZ₁ : Ω → RZ m' m → F2
  wX₁ : Ω → RX m' m → F2
  oZ₂ : Ω → Fin (T + 1) → RZ m' m' → F2
  oX₂ : Ω → Fin (T + 1) → RX m' m' → F2
  wZ₂ : Ω → RZ m' m' → F2
  wX₂ : Ω → RX m' m' → F2

namespace Stage

variable {Ω : Type*} {h : m ≤ m'} (S : Stage Ω m m' T h)

/-- **A growth stage as a gadget** from the `m × m` patch to the `m' × m'` patch: prepare `|0⟩`
on the new qubits and run the noisy first merge, then prepare `|+⟩` on the new qubits and run
the noisy second merge. -/
noncomputable def gadget :
    Gadget Ω (RQ m m → F2) (RQ m' m' → F2) (rect m m).space (rect m' m').space :=
  (((Gadget.ofIdeal (prep (emb₁ h) false) fun _ hφ => prep₁_mem h hφ).comp
    ((G₁ h).step S.decX₁ S.decZ₁ S.hX₁.1 S.hZ₁.1 S.locX₁ S.locZ₁ S.oZ₁ S.oX₁ S.wZ₁ S.wX₁)).comp
    (Gadget.ofIdeal (prep (emb₂ h) true) fun _ hφ => prep₂_mem h hφ)).comp
    ((G₂ h).step S.decX₂ S.decZ₂ S.hX₂.1 S.hZ₂.1 S.locX₂ S.locZ₂ S.oZ₂ S.oX₂ S.wZ₂ S.wX₂)

theorem gadget_fails (ω : Ω) : S.gadget.fails ω ↔
    (Fails S.decX₁ (F2.indicator (S.locX₁ ω)) ∨ Fails S.decZ₁ (F2.indicator (S.locZ₁ ω))) ∨
      (Fails S.decX₂ (F2.indicator (S.locX₂ ω)) ∨ Fails S.decZ₂ (F2.indicator (S.locZ₂ ω))) := by
  simp only [gadget, Gadget.comp, Gadget.ofIdeal, Growth.step, false_or, or_false]

/-- **The ideal stage carries the magic state of the `m × m` patch to that of the `m' × m'`
patch**, up to a nonzero scalar. -/
theorem ideal_magic (α β : ℂ) : ∃ l : ℂ, l ≠ 0 ∧
    S.gadget.ideal *ᵥ (rect m m).magic α β = l • (rect m' m').magic α β := by
  obtain ⟨l₁, hl₁, h₁⟩ := (G₁ h).proj_magic (rect m m) (prep (emb₁ h) false)
    (fun _ hφ => prep₁_mem h hφ) (fun _ => prep_ne_zero _ _)
    (fun φ => (shift_xL_prep₁ h φ).symm) (fun φ => (zph_zL_prep₁ h φ).symm) α β
  obtain ⟨l₂, hl₂, h₂⟩ := (G₂ h).proj_magic (rect m' m) (prep (emb₂ h) true)
    (fun _ hφ => prep₂_mem h hφ) (fun _ => prep_ne_zero _ _)
    (fun φ => (shift_xL_prep₂ h φ).symm) (fun φ => (zph_zL_prep₂ h φ).symm) α β
  refine ⟨l₁ * l₂, mul_ne_zero hl₁ hl₂, ?_⟩
  change ((G₂ h).proj * (prep (emb₂ h) true * ((G₁ h).proj * prep (emb₁ h) false))) *ᵥ _ = _
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h₁, Matrix.mulVec_smul,
    Matrix.mulVec_smul, Matrix.mulVec_mulVec]
  change l₁ • (((G₂ h).proj * prep (emb₂ h) true) *ᵥ (rect m' m).magic α β) = _
  rw [h₂, smul_smul]
  rfl

/-- The number of fault locations of a stage. -/
def vol (m m' T : ℕ) : ℕ :=
  Fintype.card (FrameDem.Fault (RQ m' m) (RZ m' m) T) +
    Fintype.card (FrameDem.Fault (RQ m' m) (RX m' m) T) +
    Fintype.card (FrameDem.Fault (RQ m' m') (RZ m' m') T) +
    Fintype.card (FrameDem.Fault (RQ m' m') (RX m' m') T)

variable {Loc : Type*} {path : Ω → Finset Loc}

/-- **A growth stage is witnessed**: each of its four decoders fails with a cluster bound of
distance `m + 1` (the size of the smaller patch) and degree `≤ 20`; in total
`clusterBound (vol m m' T) 20 (m + 1) p`, whatever the number of rounds. -/
theorem witnessed [DecidableEq Loc]
    (eX₁ : FrameDem.Fault (RQ m' m) (RZ m' m) T ↪ Loc)
    (eZ₁ : FrameDem.Fault (RQ m' m) (RX m' m) T ↪ Loc)
    (eX₂ : FrameDem.Fault (RQ m' m') (RZ m' m') T ↪ Loc)
    (eZ₂ : FrameDem.Fault (RQ m' m') (RX m' m') T ↪ Loc) {p : ℝ} (hp : 0 ≤ p)
    (hr : 2 * Real.exp 1 * 20 * Real.sqrt p < 1)
    (hX₁ : ∀ ω, (S.locX₁ ω).map eX₁ ⊆ path ω) (hZ₁ : ∀ ω, (S.locZ₁ ω).map eZ₁ ⊆ path ω)
    (hX₂ : ∀ ω, (S.locX₂ ω).map eX₂ ⊆ path ω) (hZ₂ : ∀ ω, (S.locZ₂ ω).map eZ₂ ⊆ path ω) :
    SurfaceComputation.Witnessed path (fun _ => p)
      ((univ.map eX₁ ∪ univ.map eZ₁) ∪ (univ.map eX₂ ∪ univ.map eZ₂)) S.gadget.fails
      (SurfaceComputation.clusterBound (vol m m' T) 20 (m + 1) p) := by
  have w1 := witnessed_fails (path := path) _ _ _ S.decX₁ S.hX₁ (HZ_rowWeightLe m' m)
    (HZ_colWeightLe m' m) (d := m + 1) (by omega) (grow₁_protX h) eX₁ hp hr S.locX₁ hX₁
  have w2 := witnessed_fails (path := path) _ _ _ S.decZ₁ S.hZ₁ (HX_rowWeightLe m' m)
    (HX_colWeightLe m' m) (d := m + 1) (by omega) (grow₁_protZ h) eZ₁ hp hr S.locZ₁ hZ₁
  have w3 := witnessed_fails (path := path) _ _ _ S.decX₂ S.hX₂ (HZ_rowWeightLe m' m')
    (HZ_colWeightLe m' m') (d := m + 1) (by omega) (grow₂_protX h) eX₂ hp hr S.locX₂ hX₂
  have w4 := witnessed_fails (path := path) _ _ _ S.decZ₂ S.hZ₂ (HX_rowWeightLe m' m')
    (HX_colWeightLe m' m') (d := m + 1) (by omega)
    (fun v hv hw => grow₂_protZ h v hv (by omega)) eZ₂ hp hr S.locZ₂ hZ₂
  refine (((w1.or (fun _ => hp) w2).or (fun _ => hp) (w3.or (fun _ => hp) w4))).mono subset_rfl
    (fun ω hω => (S.gadget_fails ω).mp hω) ?_
  rw [SurfaceComputation.clusterBound_add, SurfaceComputation.clusterBound_add,
    SurfaceComputation.clusterBound_add]
  refine le_of_eq ?_
  congr 1
  simp only [vol, Nat.cast_add]
  ring

end Stage

end Stage

end SurfaceGrowth
