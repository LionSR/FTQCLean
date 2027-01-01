/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.TensorCodes.ProductCodes
import FTQCLean.FT.Decoding.PhaseSymmetry
import FTQCLean.Stabilizer.ProductCodes.Homological.DistanceBalancing

/-!
# Distance balancing and phase errors in a product with a classical code

Evra, Kaufman and Zémor, arXiv:2004.07935, Definition 4.1 and Theorem
4.2. For a path as the second factor compare Hastings, arXiv:2102.10030,
Section II, Lemma 2. We use the convention that the bit checks are
`hgpHX`. The phase checks consist of `hgpHZ` and copies of the original
phase checks. An information set of columns suffices for these copies.

The contractions against the information words describe logical classes
of *all* phase errors. Placing an error on an information column and
decoding any number of other qubits cannot improve the best risk
modulo stabilizers on that column.
-/

open Finset Matrix Module ProductSlice

namespace CSSCode.Thickening

variable {V X W Y : Type*} [Fintype V] [Fintype X] [Fintype W] [Fintype Y]
  [DecidableEq V] [DecidableEq X] [DecidableEq W] [DecidableEq Y]
  {A : Matrix X V F2} {B : Matrix Y W F2} {C : CSSCode V} {I : Finset W}

/-- A vanishing transpose contribution to the product homology.
In particular this holds when `B` has full row rank. -/
def Full (A : Matrix X V F2) (B : Matrix Y W F2) : Prop :=
  finrank F2 (LinearCode.ofCheck Aᵀ) = 0 ∨ finrank F2 (LinearCode.ofCheck Bᵀ) = 0

/-- The generator description below agrees with this description by
contractions under `Full`. -/
def code (C : CSSCode V) (A : Matrix X V F2) (B : Matrix Y W F2) : CSSCode (Q V X W Y) where
  C_X := (hgp A B).C_X
  C_Z :=
    { carrier := {e | e ∈ (hgp A B).C_X.dual ∧
        ∀ y ∈ LinearCode.ofCheck B, project y e ∈ C.C_Z}
      add_mem' := fun he hf => ⟨Submodule.add_mem _ he.1 hf.1,
        fun y hy => by rw [project_add]; exact C.C_Z.add_mem (he.2 y hy) (hf.2 y hy)⟩
      zero_mem' := ⟨Submodule.zero_mem _, fun y _ => by
        rw [show project y (0 : Q V X W Y → F2) = 0 by ext; simp [project]]
        exact C.C_Z.zero_mem⟩
      smul_mem' := by
        intro c e he
        rcases F2.eq_zero_or_eq_one c with rfl | rfl
        · rw [zero_smul]
          exact ⟨Submodule.zero_mem _, fun y _ => by
            rw [show project y (0 : Q V X W Y → F2) = 0 by ext; simp [project]]
            exact C.C_Z.zero_mem⟩
        · rwa [one_smul] }
  orth := by
    intro x hx
    refine LinearCode.mem_dual.mpr fun z hz => ?_
    rw [dotProduct_comm]
    exact LinearCode.mem_dual.mp hz.1 _ hx

theorem mem_z {e : Q V X W Y → F2} :
    e ∈ (code C A B).C_Z ↔ e ∈ (hgp A B).C_X.dual ∧
      ∀ y ∈ LinearCode.ofCheck B, project y e ∈ C.C_Z := Iff.rfl

theorem contains : (hgp A B).C_Z ≤ (code C A B).C_Z := by
  intro e he
  refine ⟨(hgp A B).C_Z_le_C_X_dual he, fun y hy => ?_⟩
  rw [project_zero A B (LinearCode.mem_ofCheck.mp hy) he]
  exact C.C_Z.zero_mem

omit [Fintype V] [Fintype X] [Fintype Y] [DecidableEq V] [DecidableEq X] [DecidableEq Y] in
theorem project_single (X Y : Type*) (j : W) (y : W → F2) (e : V → F2) :
    project y (place X Y j e) = y j • e := by
  funext v
  simp [project, place, hgpLogicalZ, mul_comm]

omit [Fintype V] [Fintype X] [Fintype Y] [Fintype W]
  [DecidableEq V] [DecidableEq X] [DecidableEq Y] in
theorem place_add (X Y : Type*) (j : W) (e f : V → F2) :
    place X Y j (e + f) = place X Y j e + place X Y j f := by
  funext q
  rcases q with ⟨v, i⟩ | q
  · by_cases h : i = j <;> simp [place, hgpLogicalZ, h]
  · simp [place, hgpLogicalZ]

omit [Fintype V] [Fintype X] [Fintype Y] [Fintype W]
  [DecidableEq V] [DecidableEq X] [DecidableEq Y] in
@[simp]
theorem place_zero (X Y : Type*) (j : W) : place X Y j (0 : V → F2) = 0 := by
  funext v
  rcases v with v | v <;> simp [place, hgpLogicalZ]

omit [Fintype V] [Fintype X] [Fintype Y] [Fintype W]
  [DecidableEq V] [DecidableEq X] [DecidableEq Y] in
theorem place_smul (X Y : Type*) (j : W) (c : F2) (u : V → F2) :
    place X Y j (c • u) = c • place X Y j u := by
  rcases F2.eq_zero_or_eq_one c with rfl | rfl <;> simp

theorem place_dual (hA : LinearCode.ofGenerator A = C.C_X)
    {f : V → F2} (hf : f ∈ C.C_X.dual) (j : W) :
    place X Y j f ∈ (code C A B).C_X.dual := by
  rw [← hA, LinearCode.dual_ofGenerator] at hf
  exact hgpLogicalZ_mem_dual_C_X A B hf j

theorem place_mem (hA : LinearCode.ofGenerator A = C.C_X)
    {f : V → F2} (hf : f ∈ C.C_Z) (j : W) : place X Y j f ∈ (code C A B).C_Z := by
  refine ⟨place_dual hA (C.C_Z_le_C_X_dual hf) j, fun y _ => ?_⟩
  rw [project_single]
  exact C.C_Z.smul_mem _ hf

theorem project_dual (hA : LinearCode.ofGenerator A = C.C_X)
    {y : W → F2} (hy : y ∈ LinearCode.ofCheck B)
    {e : Q V X W Y → F2} (he : e ∈ (code C A B).C_X.dual) :
    project y e ∈ C.C_X.dual := by
  change e ∈ (LinearCode.ofGenerator (hgpHX A B)).dual at he
  rw [LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck] at he
  rw [← hA, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
  funext x
  rw [syndrome_project A B (LinearCode.mem_ofCheck.mp hy), he]
  simp

theorem place_mem_iff (hA : LinearCode.ofGenerator A = C.C_X)
    {y : W → F2} (hy : y ∈ LinearCode.ofCheck B) {j : W} (hj : y j = 1) (f : V → F2) :
    place X Y j f ∈ (code C A B).C_Z ↔ f ∈ C.C_Z := by
  refine ⟨fun h => ?_, fun h => place_mem hA h _⟩
  have he := (mem_z.mp h).2 y hy
  rwa [project_place X Y hj] at he

/-- A hidden phase stays hidden on any column visible to the
classical code. There is no rank assumption here. -/
theorem hides (hA : LinearCode.ofGenerator A = C.C_X)
    {y : W → F2} (hy : y ∈ LinearCode.ofCheck B) {j : W} (hj : y j = 1)
    {ρ : Finset V → ℝ} {z : V → F2} (h : C.HidesPhase ρ z) :
    (code C A B).HidesPhase (push (coord X Y j) ρ) (place X Y j z) :=
  h.push (coord X Y j) (place X Y j) (place_indicator j) (place_add X Y j)
    (fun _ hf => place_mem hA hf j) (place_dual hA h.logical j)
    (fun he => h.nontrivial ((place_mem_iff hA hy hj _).mp he))

/-- Syndrome-only failure probability modulo the CSS phase stabilizers. -/
noncomputable def risk (C : CSSCode V) (A : Matrix X V F2) (ρ : Finset V → ℝ)
    (δ : (X → F2) → V → F2) : ℝ := by
  classical
  exact ∑ D with F2.indicator D + δ (A *ᵥ F2.indicator D) ∉ C.C_Z, ρ D

/-- On a visible column, the optimal decoding risk in the product is
exactly that in the original CSS code. All other columns of the
correction and the entire auxiliary sector may be used. -/
theorem recoverable_iff (hA : LinearCode.ofGenerator A = C.C_X)
    {y : W → F2} (hy : y ∈ LinearCode.ofCheck B) {j : W} (hj : y j = 1)
    {ρ : Finset V → ℝ} (hn : ∀ D, 0 ≤ ρ D) (ε : ℝ) :
    (∃ δ, risk (code C A B) (hgpHX A B) (push (coord X Y j) ρ) δ ≤ ε) ↔
    ∃ δ, risk C A ρ δ ≤ ε := by
  classical
  unfold risk
  simp_rw [push_event, ← place_indicator, syndrome_place]
  constructor
  · rintro ⟨δ, hδ⟩
    refine ⟨fun s => project y (δ (CSSCode.placeColumn j s)), le_trans ?_ hδ⟩
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun D _ _ => hn D)
    intro D hD
    refine mem_filter.mpr ⟨mem_univ _, fun h => (mem_filter.mp hD).2 ?_⟩
    have he := (mem_z.mp h).2 _ hy
    rwa [project_add, project_place X Y hj] at he
  · rintro ⟨δ, hδ⟩
    refine ⟨fun s => place X Y j (δ fun x => s (x, j)), ?_⟩
    have hl (s : X → F2) : (fun i => CSSCode.placeColumn j s (i, j)) = s := by
      funext i; simp [CSSCode.placeColumn]
    simpa only [hl, ← place_add, place_mem_iff hA hy hj] using hδ

/-! ## Logical coordinates on an information set -/

omit [Fintype X] [Fintype Y] [Fintype V]
  [DecidableEq V] [DecidableEq X] [DecidableEq Y] [DecidableEq W] in
theorem project_sum {J : Type*} [Fintype J] (y : W → F2) (f : J → Q V X W Y → F2) :
    project y (∑ i, f i) = ∑ i, project y (f i) := by
  funext v
  simp only [project, Finset.sum_apply, sum_mul]
  rw [sum_comm]

omit [DecidableEq V] [DecidableEq X] [DecidableEq Y] in
/-- Place one word from a linear code in each chosen column. -/
def columns (X Y : Type*) (I : Finset W) (D : LinearCode F2 V) :
    (I → D) →ₗ[F2] (Q V X W Y → F2) where
  toFun f := ∑ j : I, place X Y j.val (f j).val
  map_add' := by
    intro f g
    simp only [Pi.add_apply, Submodule.coe_add, place_add, sum_add_distrib]
  map_smul' := by
    intro a f
    simp only [Pi.smul_apply, Submodule.coe_smul_of_tower, place_smul, RingHom.id_apply, smul_sum]

omit [Fintype X] [Fintype Y] [Fintype V]
  [DecidableEq V] [DecidableEq X] [DecidableEq Y] in
theorem read (hI : (LinearCode.ofCheck B).IsInfoSet I) {D : LinearCode F2 V}
    (f : I → D) (i : I) :
    project (LinearCode.infoVec hI i) (columns X Y I D f) = (f i).val := by
  change project _ (∑ j : I, place X Y j.val (f j).val) = _
  rw [project_sum]
  simp [project_single, LinearCode.infoVec_apply, ite_smul]

omit [Fintype V] [Fintype X] [Fintype Y] [DecidableEq V] [DecidableEq X] [DecidableEq Y] in
theorem columns_injective (hI : (LinearCode.ofCheck B).IsInfoSet I)
    (X : Type*) (D : LinearCode F2 V) : Function.Injective (columns X Y I D) := by
  intro f g h
  funext i
  apply Subtype.ext
  simpa only [read] using congrArg (project (LinearCode.infoVec hI i)) h

omit [DecidableEq X] [DecidableEq Y] [DecidableEq W] in
theorem logicalX_dot (v : V) (y : W → F2) (e : Q V X W Y → F2) :
    hgpLogicalX X Y v y ⬝ᵥ e = project y e v := by
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, hgpLogicalX, Sum.elim_inl,
    Sum.elim_inr, Pi.zero_apply, zero_mul, sum_const_zero, add_zero, ite_mul]
  rw [sum_comm]
  simp [project, mul_comm]

theorem bridge (hfull : Full A B) (hI : (LinearCode.ofCheck B).IsInfoSet I)
    {e : Q V X W Y → F2} (he : e ∈ (hgp A B).C_X.dual)
    (h : ∀ i : I, project (LinearCode.infoVec hI i) e = 0) :
    e ∈ (hgp A B).C_Z := by
  obtain ⟨J, hJ⟩ := LinearCode.exists_isInfoSet (LinearCode.ofCheck A)
  apply (isLogicalBasis_hgpCanonical hJ hI hfull).mem_C_Z_of_forall he
  intro i
  rw [hgpCanonicalX, logicalX_dot, h, Pi.zero_apply]

theorem read_columns (hI : (LinearCode.ofCheck B).IsInfoSet I) {D : LinearCode F2 V}
    {e : Q V X W Y → F2} (he : e ∈ (hgp A B).C_Z) (f : I → D) (i : I) :
    project (LinearCode.infoVec hI i) (e + columns X Y I D f) = (f i).val := by
  rw [project_add, project_zero A B (LinearCode.mem_ofCheck.mp (LinearCode.infoVec_mem hI i)) he,
    read, zero_add]

theorem of_columns (hA : LinearCode.ofGenerator A = C.C_X)
    (f : I → C.C_Z) : columns X Y I C.C_Z f ∈ (code C A B).C_Z :=
  Submodule.sum_mem _ fun i _ => place_mem hA (f i).property i.val

/-- To identify the logical action of a phase operator, it suffices
to contract against the canonical words of the second code. -/
theorem mem_z_iff (hA : LinearCode.ofGenerator A = C.C_X)
    (hfull : Full A B) (hI : (LinearCode.ofCheck B).IsInfoSet I)
    {e : Q V X W Y → F2} (he : e ∈ (code C A B).C_X.dual) :
    e ∈ (code C A B).C_Z ↔ ∀ i : I, project (LinearCode.infoVec hI i) e ∈ C.C_Z := by
  refine ⟨fun h i => (mem_z.mp h).2 _ (LinearCode.infoVec_mem hI i), fun h => ?_⟩
  let f : I → C.C_Z := fun i => ⟨_, h i⟩
  have hf := of_columns (B := B) hA f
  rw [← Submodule.add_mem_iff_left _ hf]
  apply contains
  refine bridge hfull hI (Submodule.add_mem _ he ((code C A B).C_Z_le_C_X_dual hf)) ?_
  intro i
  rw [project_add, read]
  exact F2.vec_add_self _

theorem phase_span (hA : LinearCode.ofGenerator A = C.C_X)
    (hfull : Full A B) (hI : (LinearCode.ofCheck B).IsInfoSet I) :
    (code C A B).C_Z = (hgp A B).C_Z ⊔ LinearMap.range (columns X Y I C.C_Z) := by
  apply le_antisymm
  · intro e he
    let f : I → C.C_Z := fun i => ⟨_, (mem_z.mp he).2 _ (LinearCode.infoVec_mem hI i)⟩
    have hf := of_columns (B := B) hA f
    refine Submodule.mem_sup.mpr ⟨e + columns X Y I C.C_Z f, ?_,
      _, LinearMap.mem_range.mpr ⟨f, rfl⟩, by rw [add_assoc, F2.vec_add_self, add_zero]⟩
    refine bridge hfull hI (Submodule.add_mem _ (mem_z.mp he).1 (mem_z.mp hf).1) ?_
    intro i
    rw [project_add, read]
    exact F2.vec_add_self _
  · refine sup_le contains (fun _ he => ?_)
    obtain ⟨f, rfl⟩ := LinearMap.mem_range.mp he
    exact of_columns hA f

theorem phase_rank (hA : LinearCode.ofGenerator A = C.C_X)
    (hfull : Full A B) (hI : (LinearCode.ofCheck B).IsInfoSet I) :
    finrank F2 (code C A B).C_Z = finrank F2 (hgp A B).C_Z + #I * finrank F2 C.C_Z := by
  let L := columns X Y I C.C_Z
  have hi : (hgp A B).C_Z ⊓ LinearMap.range L = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun e he => ?_
    obtain ⟨f, hf⟩ := LinearMap.mem_range.mp he.2
    have hf0 : f = 0 := by
      funext i
      apply Subtype.ext
      have h := project_zero A B (LinearCode.mem_ofCheck.mp (LinearCode.infoVec_mem hI i)) he.1
      rw [← hf] at h
      exact (read hI f i).symm.trans h
    rw [← hf, hf0, map_zero]
  have h := Submodule.finrank_sup_add_finrank_inf_eq (hgp A B).C_Z (LinearMap.range L)
  rw [hi, finrank_bot, add_zero, LinearMap.finrank_range_of_inj (columns_injective hI X _),
    finrank_pi_fintype, sum_const, card_univ, Fintype.card_coe, smul_eq_mul] at h
  rw [phase_span hA hfull hI]
  exact h

/-- Evra–Kaufman–Zémor Theorem 4.2, dimension. Either transpose code
may have dimension zero. -/
theorem numLogical (hA : LinearCode.ofGenerator A = C.C_X) (hfull : Full A B) :
    (code C A B).toStabCode.numLogical =
      C.toStabCode.numLogical * finrank F2 (LinearCode.ofCheck B) := by
  obtain ⟨I, hI⟩ := LinearCode.exists_isInfoSet (LinearCode.ofCheck B)
  have h := (code C A B).numLogical_toStabCode_add
  rw [phase_rank hA hfull hI, hI.card_eq_finrank,
    show (code C A B).C_X = (hgp A B).C_X from rfl] at h
  have hg := (hgp A B).numLogical_toStabCode_add
  rw [numLogical_hgp] at hg
  have hk : finrank F2 (LinearCode.ofCheck A) =
      C.toStabCode.numLogical + finrank F2 C.C_Z := by
    rw [← LinearCode.dual_ofGenerator, hA]
    have := LinearCode.finrank_dual_add_finrank C.C_X
    have := C.numLogical_toStabCode_add
    omega
  have hz : finrank F2 (LinearCode.ofCheck Aᵀ) * finrank F2 (LinearCode.ofCheck Bᵀ) = 0 :=
    hfull.elim (fun ha => by rw [ha, zero_mul]) (fun hb => by rw [hb, mul_zero])
  rw [hz, add_zero, hk, add_mul, mul_comm (finrank F2 C.C_Z)] at hg
  unfold Q at h
  omega

/-! ## Exact distances -/

/-- A product operator supported in the first block. -/
def tile (X Y : Type*) (x : V → F2) (y : W → F2) : Q V X W Y → F2 :=
  Sum.elim (LinearCode.tensor x y) 0

/-- Read a single column of the bit component. -/
def extract (x : Q V X W Y → F2) (j : W) (v : V) := x (.inl (v, j))

omit [DecidableEq V] [DecidableEq X] [DecidableEq W] [DecidableEq Y] in
theorem weight_tile (x : V → F2) (y : W → F2) :
    hammingNorm (tile X Y x y) = hammingNorm x * hammingNorm y := by
  rw [tile, F2.hammingNorm_sumElim, LinearCode.hammingNorm_tensor, hammingNorm_zero, add_zero]

omit [DecidableEq V] [DecidableEq X] [DecidableEq W] [DecidableEq Y] in
theorem weight_extract (x : Q V X W Y → F2) :
    ∑ j, hammingNorm (extract x j) ≤ hammingNorm x := by
  unfold extract
  simp only [hammingNorm, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
  rw [sum_comm]
  exact Nat.le_add_right _ _

omit [DecidableEq V] [DecidableEq X] [DecidableEq W] [DecidableEq Y] in
theorem tile_dot (x : V → F2) (y : W → F2) (e : Q V X W Y → F2) :
    tile X Y x y ⬝ᵥ e = x ⬝ᵥ project y e := by
  simp only [tile, LinearCode.tensor, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, sum_const_zero, add_zero, project, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [DecidableEq V] [DecidableEq X] [DecidableEq Y] in
theorem place_dot (j : W) (u : V → F2) (x : Q V X W Y → F2) :
    place X Y j u ⬝ᵥ x = u ⬝ᵥ extract x j := by
  simp [place, hgpLogicalZ, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, extract,
    ite_mul]

omit [Fintype V] [Fintype X] [Fintype Y] [DecidableEq V] [DecidableEq X] [DecidableEq W]
  [DecidableEq Y] in
theorem project_tile (u : V → F2) (w y : W → F2) :
    project y (tile X Y u w) = (w ⬝ᵥ y) • u := by
  funext v
  simp [tile, LinearCode.tensor, project, dotProduct, mul_sum, mul_comm, mul_left_comm]

theorem tile_dual {x : V → F2} (hx : x ∈ C.C_Z.dual)
    {y : W → F2} (hy : y ∈ LinearCode.ofCheck B) :
    tile X Y x y ∈ (code C A B).C_Z.dual := by
  refine LinearCode.mem_dual.mpr fun e he => ?_
  rw [dotProduct_comm, tile_dot, dotProduct_comm]
  exact LinearCode.mem_dual.mp hx _ ((mem_z.mp he).2 _ hy)

theorem extract_x (hA : LinearCode.ofGenerator A = C.C_X)
    {x : Q V X W Y → F2} (hx : x ∈ (code C A B).C_X) (j : W) :
    extract x j ∈ C.C_X := by
  rw [← LinearCode.dual_dual C.C_X]
  refine LinearCode.mem_dual.mpr fun u hu => ?_
  rw [← place_dot, dotProduct_comm]
  exact LinearCode.mem_dual.mp (place_dual hA hu j) _ hx

theorem extract_dual (hA : LinearCode.ofGenerator A = C.C_X)
    {x : Q V X W Y → F2} (hx : x ∈ (code C A B).C_Z.dual) (j : W) :
    extract x j ∈ C.C_Z.dual := by
  refine LinearCode.mem_dual.mpr fun u hu => ?_
  rw [← place_dot]
  exact LinearCode.mem_dual.mp hx _ (place_mem hA hu j)

/-- Any base phase and classical check produce a phase stabilizer. -/
theorem tile_mem {u : V → F2} (hu : u ∈ LinearCode.ofCheck A)
    {w : W → F2} (hw : w ∈ (LinearCode.ofCheck B).dual) :
    tile X Y u w ∈ (code C A B).C_Z := by
  refine ⟨?_, fun y hy => ?_⟩
  · change tile X Y u w ∈ (LinearCode.ofGenerator (hgpHX A B)).dual
    rw [LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
    funext ⟨i, j⟩
    have h := congrFun (LinearCode.mem_ofCheck.mp hu) i
    simp only [mulVec, dotProduct, Pi.zero_apply] at h
    simp only [syndrome, tile, LinearCode.tensor, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, mul_zero, sum_const_zero, add_zero, ← mul_assoc, ← sum_mul, h, zero_mul]
  · rw [project_tile, dotProduct_comm, LinearCode.mem_dual.mp hw _ hy, zero_smul]
    exact C.C_Z.zero_mem

/-- Pair the bit operator on each column with a fixed phase word. -/
def signs (u : V → F2) (x : Q V X W Y → F2) (j : W) := u ⬝ᵥ extract x j

theorem signs_mem {u : V → F2} (hu : u ∈ LinearCode.ofCheck A)
    {x : Q V X W Y → F2} (hx : x ∈ (code C A B).C_Z.dual) :
    signs u x ∈ LinearCode.ofCheck B := by
  rw [← LinearCode.dual_dual (LinearCode.ofCheck B)]
  refine LinearCode.mem_dual.mpr fun w hw => ?_
  have h := LinearCode.mem_dual.mp hx _ (tile_mem hu hw)
  rw [tile_dot] at h
  simp only [dotProduct, project, mul_sum] at h
  simp only [dotProduct, signs, extract, mul_sum]
  rw [sum_comm]
  exact (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring).trans h

theorem signs_nonzero (hfull : Full A B) {x : Q V X W Y → F2}
    (hx : x ∈ (code C A B).C_Z.dual) (hn : x ∉ (code C A B).C_X) :
    ∃ u ∈ LinearCode.ofCheck A, signs u x ≠ 0 := by
  obtain ⟨J, hJ⟩ := LinearCode.exists_isInfoSet (LinearCode.ofCheck A)
  obtain ⟨I, hI⟩ := LinearCode.exists_isInfoSet (LinearCode.ofCheck B)
  by_contra! h
  apply hn
  apply (isLogicalBasis_hgpCanonical hJ hI hfull).mem_C_X_of_forall
    (LinearCode.dual_anti contains hx)
  intro i
  rw [dotProduct_comm]
  change place X Y i.2.val (LinearCode.infoVec hJ i.1) ⬝ᵥ x = 0
  rw [place_dot]
  exact congrFun (h _ (LinearCode.infoVec_mem hJ i.1)) i.2.val

theorem weight_logical (hA : LinearCode.ofGenerator A = C.C_X) (hfull : Full A B)
    {x : Q V X W Y → F2} (hx : x ∈ (code C A B).C_Z.dual) (hn : x ∉ (code C A B).C_X) :
    C.xDistance * ClassicalCode.minDist (LinearCode.ofCheck B : Set (W → F2)) ≤ hammingNorm x := by
  obtain ⟨u, hu, he⟩ := signs_nonzero hfull hx hn
  have hu' : u ∈ C.C_X.dual := by rwa [← hA, LinearCode.dual_ofGenerator]
  let T := F2.support (signs u x)
  have ht : ClassicalCode.minDist (LinearCode.ofCheck B : Set (W → F2)) ≤ #T := by
    rw [show #T = _ from F2.card_support (signs u x)]
    exact LinearCode.minDist_le_hammingNorm _ (signs_mem hu hx) he
  have hle (j : W) (hj : j ∈ T) : C.xDistance ≤ hammingNorm (extract x j) := by
    refine xDistance_le (extract_dual hA hx j) (fun hm => F2.mem_support.mp hj ?_)
    exact (dotProduct_comm _ _).trans (LinearCode.mem_dual.mp hu' _ hm)
  calc
    _ ≤ C.xDistance * #T := mul_le_mul_right ht _
    _ = ∑ _ ∈ T, C.xDistance := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ j ∈ T, (hammingNorm (extract x j) : ℕ∞) := sum_le_sum hle
    _ ≤ ∑ j : W, (hammingNorm (extract x j) : ℕ∞) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => bot_le
    _ ≤ _ := by rw [← Nat.cast_sum]; exact_mod_cast weight_extract x

/-- Evra–Kaufman–Zémor Theorem 4.2, exact bit distance. -/
theorem xDistance (hA : LinearCode.ofGenerator A = C.C_X) (hfull : Full A B) :
    (code C A B).xDistance =
      C.xDistance * ClassicalCode.minDist (LinearCode.ofCheck B : Set (W → F2)) := by
  refine le_antisymm ?_ (le_iInf fun x => weight_logical hA hfull x.property.1 x.property.2)
  have hpos := ClassicalCode.one_le_minDist (LinearCode.ofCheck B : Set (W → F2))
  unfold CSSCode.xDistance
  rw [ENat.iInf_mul_of_ne (ne_of_gt (zero_lt_one.trans_le hpos))]
  refine le_iInf fun ⟨x, hx, hn⟩ => ?_
  by_cases hb : LinearCode.ofCheck B = ⊥
  · have hx0 : x ≠ 0 := fun h => hn (h.symm ▸ C.C_X.zero_mem)
    rw [hb, LinearCode.minDist_bot, ENat.mul_top
      (by exact_mod_cast (hammingNorm_pos_iff.mpr hx0).ne')]
    exact le_top
  obtain ⟨y, hy, hy0, hd⟩ := LinearCode.exists_hammingNorm_eq_minDist _ hb
  have ht : tile X Y x y ∉ (code C A B).C_X := by
    intro h
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hy0
    have he : extract (tile X Y x y) j = x := by
      funext v
      simp [extract, tile, LinearCode.tensor, F2.eq_one_of_ne_zero (show y j ≠ 0 from hj)]
    exact hn (he ▸ extract_x hA h j)
  have hw := xDistance_le (tile_dual hx hy) ht
  rw [weight_tile, Nat.cast_mul, ← hd] at hw
  exact hw

/-- Evra–Kaufman–Zémor Theorem 4.2, phase distance for a nonzero
classical code. The extra condition rules out an empty logical sector,
where this library uses infinite distance. -/
theorem zDistance (hA : LinearCode.ofGenerator A = C.C_X)
    (hb : LinearCode.ofCheck B ≠ ⊥) :
    (code C A B).zDistance = C.zDistance := by
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hy0
  have hj' := F2.eq_one_of_ne_zero (show y j ≠ 0 from hj)
  apply ENat.eq_of_forall_natCast_le_iff
  intro d
  rw [le_zDistance_iff, le_zDistance_iff]
  constructor
  · intro h f hf hw
    exact (place_mem_iff hA hy hj' _).mp (h _ (place_dual hA hf j) (by rwa [weight_place]))
  · intro h e he hw
    refine ⟨he, fun v hv => ?_⟩
    exact h _ (project_dual hA hv he) ((weight_project v e).trans_lt hw)

/-- A logical basis of the balanced code. Its phases occupy
distinct information columns, and its bit operators are products
with the dual classical representatives. -/
theorem basis (hA : LinearCode.ofGenerator A = C.C_X)
    (hfull : Full A B) (hI : (LinearCode.ofCheck B).IsInfoSet I)
    {K : Type*} [Fintype K] {lx lz : K → V → F2} (hb : C.IsLogicalBasis lx lz) :
    (code C A B).IsLogicalBasis
      (fun j : K × I => tile X Y (lx j.1) (LinearCode.infoVec hI j.2))
      (fun j : K × I => place X Y j.2.val (lz j.1)) := by
  classical
  apply IsLogicalBasis.ofPairing
  · exact fun j => tile_dual (hb.lx_mem _) (LinearCode.infoVec_mem _ _)
  · exact fun j => place_dual hA (hb.lz_mem _) _
  · rintro ⟨a, i⟩ ⟨c, j⟩
    rw [dotProduct_comm, tile_dot, project_single, dotProduct_smul, dotProduct_comm,
      hb.lz_dotProduct_lx, LinearCode.infoVec_apply]
    simp only [smul_eq_mul, Prod.mk.injEq]
    split_ifs <;> simp_all
  · rw [Fintype.card_prod, Fintype.card_coe, hb.card_eq, hI.card_eq_finrank, numLogical hA hfull]

/-! ## Sparse checks, with a separate information set for each phase row -/

variable {Z : Type*} [Fintype Z] {D : Matrix Z V F2} {J : Z → Finset W}

/-- One copy of phase row `r` at every position in `J r`. -/
def copies (X Y : Type*) (D : Matrix Z V F2) (J : Z → Finset W) :
    Matrix (Σ r, ↥(J r)) (Q V X W Y) F2 :=
  Matrix.of fun i => place X Y i.2.val (D.row i.1)

/-- The phase matrix includes the product checks and the selected
copies. The bit matrix is `hgpHX A B`. -/
def phase (A : Matrix X V F2) (B : Matrix Y W F2) (D : Matrix Z V F2) (J : Z → Finset W) :=
  (hgpHZ A B).fromRows (copies X Y D J)

omit [Fintype Z] in
theorem rows_le (hA : LinearCode.ofGenerator A = C.C_X)
    (hD : LinearCode.ofGenerator D = C.C_Z) :
    LinearCode.ofGenerator (phase A B D J) ≤ (code C A B).C_Z := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  rcases i with i | i
  · exact contains (A := A) (B := B) (LinearCode.row_mem_ofGenerator _ i)
  · exact place_mem hA (show D.row i.1 ∈ C.C_Z by
      rw [← hD]; exact LinearCode.row_mem_ofGenerator _ _) i.2.val

omit [Fintype Z] in
theorem bridge_le : (hgp A B).C_Z ≤ LinearCode.ofGenerator (phase A B D J) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact LinearCode.row_mem_ofGenerator (phase A B D J) (.inl i)

omit [Fintype Z] [DecidableEq X] in
theorem copy_mem (hA : LinearCode.ofGenerator A = C.C_X) (hD : LinearCode.ofGenerator D = C.C_Z)
    (hfull : Full A B) (hJ : ∀ r, (LinearCode.ofCheck B).IsInfoSet (J r)) (r : Z) (j : W) :
    place X Y j (D.row r) ∈ LinearCode.ofGenerator (phase A B D J) := by
  classical
  let d : C.C_Z := ⟨D.row r, by rw [← hD]; exact LinearCode.row_mem_ofGenerator D _⟩
  let f : ↥(J r) → C.C_Z := fun i => LinearCode.infoVec (hJ r) i j • d
  have hf : columns X Y (J r) C.C_Z f ∈ LinearCode.ofGenerator (phase A B D J) := by
    refine Submodule.sum_mem _ (fun i _ => ?_)
    have hr : place X Y i.val (D.row r) ∈ LinearCode.ofGenerator (phase A B D J) :=
      LinearCode.row_mem_ofGenerator (phase A B D J) (.inr ⟨r, i⟩)
    change place X Y i.val (LinearCode.infoVec (hJ r) i j • D.row r) ∈ _
    rw [place_smul]
    exact Submodule.smul_mem _ _ hr
  rw [← Submodule.add_mem_iff_left _ hf]
  apply bridge_le
  have hd := place_dual (B := B) hA (C.C_Z_le_C_X_dual d.property) j
  have hg := (mem_z.mp (of_columns (B := B) hA f)).1
  refine bridge hfull (hJ r) (Submodule.add_mem _ hd hg) ?_
  intro i
  rw [project_add, read, project_single]
  exact F2.vec_add_self _

omit [Fintype Z] [DecidableEq X] in
theorem place_generator (hA : LinearCode.ofGenerator A = C.C_X)
    (hD : LinearCode.ofGenerator D = C.C_Z)
    (hfull : Full A B) (hJ : ∀ r, (LinearCode.ofCheck B).IsInfoSet (J r)) (j : W)
    {u : V → F2} (hu : u ∈ C.C_Z) :
    place X Y j u ∈ LinearCode.ofGenerator (phase A B D J) := by
  rw [← hD, LinearCode.ofGenerator] at hu
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r, rfl⟩ := hx
    exact copy_mem hA hD hfull hJ r j
  | zero => rw [place_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [place_add]
    exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [place_smul]
    exact Submodule.smul_mem _ _ hx

omit [Fintype Z] in
/-- Each phase check may use its own information set of heights.
For the repetition code this permits any one height per row. -/
theorem generated (hA : LinearCode.ofGenerator A = C.C_X)
    (hD : LinearCode.ofGenerator D = C.C_Z)
    (hfull : Full A B) (hJ : ∀ r, (LinearCode.ofCheck B).IsInfoSet (J r)) :
    LinearCode.ofGenerator (phase A B D J) = (code C A B).C_Z := by
  obtain ⟨I, hI⟩ := LinearCode.exists_isInfoSet (LinearCode.ofCheck B)
  refine le_antisymm (rows_le hA hD) ?_
  rw [phase_span hA hfull hI]
  refine sup_le bridge_le (fun _ he => ?_)
  obtain ⟨f, rfl⟩ := LinearMap.mem_range.mp he
  exact Submodule.sum_mem _ fun i _ => place_generator hA hD hfull hJ i.val (f i).property

omit [Fintype Z] in
theorem orth (hA : LinearCode.ofGenerator A = C.C_X)
    (hD : LinearCode.ofGenerator D = C.C_Z) : hgpHX A B * (phase A B D J)ᵀ = 0 := by
  rw [← LinearCode.ofGenerator_le_ofCheck_iff, ← LinearCode.dual_ofGenerator]
  exact (rows_le hA hD).trans (code C A B).C_Z_le_C_X_dual

theorem ofCheck_eq (hA : LinearCode.ofGenerator A = C.C_X)
    (hD : LinearCode.ofGenerator D = C.C_Z)
    (hfull : Full A B) (hJ : ∀ r, (LinearCode.ofCheck B).IsInfoSet (J r)) :
    CSSCode.ofCheck (hgpHX A B) (phase A B D J) (orth hA hD) = code C A B := by
  apply CSSCode.ext
  · rfl
  · exact generated hA hD hfull hJ

/-- Number of selected phase rows at a given qubit and height. -/
def load (D : Matrix Z V F2) (J : Z → Finset W) (v : V) (j : W) : ℕ :=
  #{r | D r v ≠ 0 ∧ j ∈ J r}

omit [Fintype V] [Fintype X] [Fintype Y] [Fintype W]
  [DecidableEq V] [DecidableEq X] [DecidableEq Y] in
theorem load_le (v : V) (j : W) : load D J v j ≤ hammingNorm (D.col v) := by
  apply card_le_card
  exact fun r hr => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hr).2.1⟩

omit [Fintype V] [Fintype X] [Fintype Y] [Fintype W]
  [DecidableEq V] [DecidableEq X] [DecidableEq Y] in
theorem col_copies (v : V) (j : W) :
    hammingNorm ((copies X Y D J).col (.inl (v, j))) = load D J v j := by
  have h (i : Σ r, ↥(J r)) :
      (copies X Y D J).col (.inl (v, j)) i ≠ 0 ↔ j = i.2.val ∧ D i.1 v ≠ 0 := by
    simp [copies, place, hgpLogicalZ]
  rw [← F2.card_support]
  refine le_antisymm (card_le_card_of_injOn Sigma.fst ?_ ?_)
    (card_le_card_of_surjOn Sigma.fst ?_)
  · intro i hi
    obtain ⟨rfl, hn⟩ := (h i).mp (F2.mem_support.mp hi)
    exact mem_filter.mpr ⟨mem_univ _, hn, i.2.property⟩
  · rintro ⟨r, a⟩ ha ⟨s, c⟩ hc (he : r = s)
    subst s
    have he := ((h _).mp (F2.mem_support.mp ha)).1.symm.trans
      ((h _).mp (F2.mem_support.mp hc)).1
    exact congrArg (Sigma.mk r) (Subtype.ext he)
  · intro r hr
    obtain ⟨_, hn, hj⟩ := mem_filter.mp hr
    exact ⟨⟨r, j, hj⟩, F2.mem_support.mpr ((h _).mpr ⟨rfl, hn⟩), rfl⟩

omit [Fintype X] [Fintype W] [DecidableEq X] in
theorem col_phase (v : V) (j : W) :
    hammingNorm ((phase A B D J).col (.inl (v, j))) =
      hammingNorm (B.col j) + load D J v j := by
  have he : (phase A B D J).col (.inl (v, j)) = Sum.elim ((hgpHZ A B).col (.inl (v, j)))
      ((copies X Y D J).col (.inl (v, j))) := by funext q; cases q <;> rfl
  rw [he, F2.hammingNorm_sumElim, hammingNorm_col_hgpHZ_inl, col_copies]

omit [Fintype X] [Fintype W] [DecidableEq X] in
theorem col_aux (x : X) (i : Y) :
    hammingNorm ((phase A B D J).col (.inr (x, i))) = hammingNorm (A.row x) := by
  have he : (phase A B D J).col (.inr (x, i)) = Sum.elim ((hgpHZ A B).col (.inr (x, i)))
      ((copies X Y D J).col (.inr (x, i))) := by funext q; cases q <;> rfl
  rw [he, F2.hammingNorm_sumElim, hammingNorm_col_hgpHZ_inr,
    show (copies X Y D J).col (.inr (x, i)) = 0 from rfl, hammingNorm_zero, add_zero]

omit [Fintype Z] [DecidableEq X] in
theorem phase_rows {a d r : ℕ} (ha : A.ColWeightLe a) (hd : D.RowWeightLe d)
    (hr : B.RowWeightLe r) : (phase A B D J).RowWeightLe (max (r + a) d) := by
  rintro (i | i)
  · exact ((rowWeightLe_hgpHZ ha hr) i).trans (le_max_left _ _)
  · change hammingNorm (place X Y i.2.val (D.row i.1)) ≤ _
    rw [weight_place]
    exact (hd _).trans (le_max_right _ _)

omit [Fintype X] [Fintype W] [DecidableEq X] in
theorem phase_cols {a c r : ℕ} (ha : A.RowWeightLe a) (hc : B.ColWeightLe c)
    (hr : ∀ v j, load D J v j ≤ r) :
    (phase A B D J).ColWeightLe (max (c + r) a) := by
  rintro (⟨v, j⟩ | ⟨x, i⟩)
  · rw [col_phase]
    exact (Nat.add_le_add (hc j) (hr v j)).trans (le_max_left _ _)
  · rw [col_aux]
    exact (ha _).trans (le_max_right _ _)

/-- Uniform row and column bounds, independent of the number of
classical bits and the choices of information sets. -/
theorem sparsity {a c d e r s : ℕ} (ha : A.RowWeightLe a) (hc : A.ColWeightLe c)
    (hd : D.RowWeightLe d) (he : D.ColWeightLe e)
    (hr : B.RowWeightLe r) (hs : B.ColWeightLe s) :
    (hgpHX A B).RowWeightLe (a + s) ∧ (hgpHX A B).ColWeightLe (max c r) ∧
    (phase A B D J).RowWeightLe (max (r + c) d) ∧
    (phase A B D J).ColWeightLe (max (s + e) a) :=
  ⟨rowWeightLe_hgpHX ha hs, colWeightLe_hgpHX hc hr, phase_rows hc hd hr,
    phase_cols ha hs (fun v j => (load_le v j).trans (he _))⟩

/-! ## Compatibility with the chain-complex formulation -/

section Based

variable {R N : Type} [Fintype R] [Fintype N] [DecidableEq R] [DecidableEq N]
  {T : BasedComplex} {H : Matrix R N F2}

omit [Fintype R] [Fintype N] [DecidableEq R] in
theorem checkX_eq : DistanceBalancing.checkX T H = hgpHX (T.d 0) H := by
  ext ⟨x, j⟩ (⟨v, k⟩ | ⟨z, i⟩) <;> simp [DistanceBalancing.checkX]

omit [Fintype R] [Fintype N] in
theorem checkZ_row (p : T.Cell 1 × R) :
    (DistanceBalancing.checkZ T H).row (.inr p) = (hgpHZ (T.d 0) H).row p := by
  funext q
  rcases p with ⟨v, i⟩
  rcases q with ⟨w, j⟩ | ⟨x, k⟩ <;> simp [DistanceBalancing.checkZ]

omit [Fintype R] [Fintype N] in
theorem checkZ_copy (r : T.Cell 2) (j : N) :
    (DistanceBalancing.checkZ T H).row (.inl (r, j)) =
      place (T.Cell 0) R j ((T.d 1)ᵀ.row r) := by
  funext q
  rcases q with q | q
  · simp [DistanceBalancing.checkZ, place, hgpLogicalZ, eq_comm]
  · rfl

/-- The new presentation gives exactly the library's distance-balanced
code. Thus choosing heights independently for the phase generators
removes redundant checks without changing the stabilizer group. -/
theorem eq_distanceBalancing (hfull : Full (T.d 0) H) :
    code (T.css 0) (T.d 0) H = DistanceBalancing.code T H := by
  obtain ⟨I, hI⟩ := LinearCode.exists_isInfoSet (LinearCode.ofCheck H)
  apply CSSCode.ext
  · change LinearCode.ofGenerator (hgpHX (T.d 0) H) =
      LinearCode.ofGenerator (DistanceBalancing.checkX T H)
    rw [checkX_eq]
  · change _ = LinearCode.ofGenerator (DistanceBalancing.checkZ T H)
    refine le_antisymm ?_ ?_
    · rw [← generated (T.css_C_X 0).symm (T.css_C_Z 0).symm hfull (fun _ => hI)]
      apply Submodule.span_le.mpr
      rintro _ ⟨p | p, rfl⟩
      · have h := LinearCode.row_mem_ofGenerator (DistanceBalancing.checkZ T H) (.inr p)
        rw [checkZ_row] at h
        exact h
      · have h := LinearCode.row_mem_ofGenerator (DistanceBalancing.checkZ T H)
          (.inl (p.1, p.2.val))
        rw [checkZ_copy] at h
        exact h
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨r, j⟩ | p, rfl⟩
      · rw [checkZ_copy]
        exact place_mem (T.css_C_X 0).symm
          (by rw [T.css_C_Z]; exact LinearCode.row_mem_ofGenerator _ _) _
      · rw [checkZ_row]
        exact contains (A := T.d 0) (B := H) (LinearCode.row_mem_ofGenerator _ _)

end Based

end CSSCode.Thickening
