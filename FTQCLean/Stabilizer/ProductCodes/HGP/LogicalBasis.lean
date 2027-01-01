/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CSSLogicalBasis
import FTQCLean.Stabilizer.ProductCodes.HGP.Homomorphism

/-!
# The canonical logical basis of a hypergraph product code; puncturing on information sets

Xu et al., arXiv:2407.18490, §II.E and §III.D.1. An *information set* of a linear code `C ⊆ K^ι`
is a set `I` of coordinates such that restriction to `I` is a bijection `C ≃ K^I`. For every
`a ∈ I` there is a unique codeword `b_a ∈ C` whose restriction to `I` is the unit vector `e_a`;
these are the rows of the canonical generator matrix `G_c = (I_k, h^T)` of the source.

For the hypergraph product `CSSCode.hgp A B` the vectors
`X̄_{a,b} = e_a ⊗ b^B_b` and `Z̄_{a,b} = b^A_a ⊗ e_b` (on the `nA × nB` block, zero elsewhere),
for `a` in an information set of `ker A` and `b` in one of `ker B`, are `X`- and `Z`-logical
operators, and `X̄_{a,b} ⬝ᵥ Z̄_{a',b'} = δ_{aa'} δ_{bb'}` (eq. (HGP_canonical_logicals)). They are
independent modulo the stabilizers, and when `ker Aᵀ` or `ker Bᵀ` is zero (the full-rank
hypothesis of the source) there are exactly `numLogical` of them.

**Convention.** The source writes `HGP(H₁, H₂)` with `H_X = (I ⊗ H₂, H₁ᵀ ⊗ I)`; this is
`CSSCode.hgp H₂ H₁` with the two tensor factors exchanged. In the library convention used here
the first factor `A` plays the role of the source's horizontal code `H₂`.

Puncturing a check matrix never decreases the distance of its kernel, and puncturing on a subset
`S` of an information set `I` leaves `I ∖ S` an information set, so the kernel loses exactly
`|S|` dimensions (§II.E).

## Main definitions

* `LinearCode.IsInfoSet`, `LinearCode.infoVec`: information sets and the canonical codewords.
* `hgpLogicalX`, `hgpLogicalZ`: the product vectors `e_a ⊗ v` and `u ⊗ e_b`.

## Main statements

* `LinearCode.exists_isInfoSet`, `LinearCode.IsInfoSet.card_eq_finrank`.
* `minDist_le_minDist_punctureAugment`: puncturing and augmenting do not decrease the distance.
* `LinearCode.IsInfoSet.puncture`, `finrank_ofCheck_puncture_add_card`.
* `hgpLogicalX_mem_dual_C_Z`, `hgpLogicalZ_mem_dual_C_X`, `hgpLogicalX_dotProduct_hgpLogicalZ`.
* `hgp_canonical_dotProduct`, `hgp_canonical_X_independent`, `hgp_canonical_Z_independent`,
  `card_canonical_eq_numLogical_hgp`, `isLogicalBasis_hgpCanonical`: the canonical logical basis.
-/

open Matrix

namespace LinearCode

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- `I` is an **information set** of `C`: restriction to `I` is a bijection from `C` onto
`I → K` (Huffman–Pless; arXiv:2407.18490, §II.E). -/
def IsInfoSet (C : LinearCode K ι) (I : Finset ι) : Prop :=
  (∀ c ∈ C, (∀ i ∈ I, c i = 0) → c = 0) ∧ ∀ v : I → K, ∃ c ∈ C, ∀ i : I, c i = v i

omit [Fintype ι] [DecidableEq ι] in
/-- Every linear code has an information set. -/
theorem exists_isInfoSet [Finite ι] (C : LinearCode K ι) : ∃ I, IsInfoSet C I := by
  classical
  have := Fintype.ofFinite ι
  induction h : Module.finrank K C using Nat.strong_induction_on generalizing C with
  | _ n ih =>
  by_cases hC : C = ⊥
  · subst hC
    refine ⟨∅, fun c hc _ => (Submodule.mem_bot K).1 hc, fun v => ⟨0, Submodule.zero_mem _, ?_⟩⟩
    rintro ⟨i, hi⟩
    exact absurd hi (Finset.notMem_empty i)
  · obtain ⟨c₀, hc₀, hc₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
    obtain ⟨i₀, hi₀⟩ : ∃ i, c₀ i ≠ 0 := Function.ne_iff.1 hc₀0
    let C' : LinearCode K ι := C ⊓ LinearMap.ker (LinearMap.proj i₀)
    have hlt : C' < C := by
      refine lt_of_le_of_ne inf_le_left fun heq => ?_
      have : c₀ ∈ C' := heq ▸ hc₀
      exact hi₀ (LinearMap.mem_ker.1 this.2)
    have hrank : Module.finrank K C' < n := h ▸ Submodule.finrank_lt_finrank_of_lt hlt
    obtain ⟨I', hinj', hsurj'⟩ := ih _ hrank C' rfl
    have hi₀I' : i₀ ∉ I' := by
      intro hmem
      obtain ⟨c, hc, hcv⟩ := hsurj' (fun _ => 1)
      have h1 := hcv ⟨i₀, hmem⟩
      have h0 : c i₀ = 0 := LinearMap.mem_ker.1 hc.2
      rw [h0] at h1
      exact zero_ne_one h1
    refine ⟨insert i₀ I', fun c hc hcI => ?_, fun v => ?_⟩
    · have hc' : c ∈ C' := ⟨hc, LinearMap.mem_ker.2 (hcI i₀ (Finset.mem_insert_self _ _))⟩
      exact hinj' c hc' fun i hi => hcI i (Finset.mem_insert_of_mem hi)
    · set c₁ : ι → K := (v ⟨i₀, Finset.mem_insert_self _ _⟩ / c₀ i₀) • c₀ with hc₁
      have hc₁C : c₁ ∈ C := C.smul_mem _ hc₀
      have hc₁i₀ : c₁ i₀ = v ⟨i₀, Finset.mem_insert_self _ _⟩ := by
        simp [hc₁, div_mul_cancel₀ _ hi₀]
      obtain ⟨c₂, hc₂, hc₂v⟩ := hsurj' fun i =>
        v ⟨i.val, Finset.mem_insert_of_mem i.property⟩ - c₁ i.val
      refine ⟨c₁ + c₂, C.add_mem hc₁C hc₂.1, ?_⟩
      rintro ⟨i, hi⟩
      rcases Finset.mem_insert.1 hi with rfl | hi'
      · have h0 : c₂ i = 0 := LinearMap.mem_ker.1 hc₂.2
        simp [hc₁i₀, h0]
      · have := hc₂v ⟨i, hi'⟩
        simp only at this
        simp [this]

/-- Restriction of the codewords of `C` to the coordinates `I`. -/
def restrictMap (C : LinearCode K ι) (I : Finset ι) : C →ₗ[K] (I → K) where
  toFun c i := (c : ι → K) i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The restriction of `C` to an information set `I`, as a linear equivalence `C ≃ (I → K)`. -/
noncomputable def IsInfoSet.equiv {C : LinearCode K ι} {I : Finset ι} (hI : IsInfoSet C I) :
    C ≃ₗ[K] (I → K) :=
  LinearEquiv.ofBijective (restrictMap C I)
    ⟨fun c c' hcc' => by
      have h := hI.1 ((c : ι → K) - c') (C.sub_mem c.property c'.property) fun i hi => by
        have := congrFun hcc' ⟨i, hi⟩
        simp only [restrictMap, LinearMap.coe_mk, AddHom.coe_mk] at this
        simp [this]
      exact Subtype.ext (sub_eq_zero.1 h),
     fun v => by
      obtain ⟨c, hc, hcv⟩ := hI.2 v
      exact ⟨⟨c, hc⟩, funext hcv⟩⟩

omit [Fintype ι] [DecidableEq ι] in
/-- An information set has `dim C` elements. -/
theorem IsInfoSet.card_eq_finrank {C : LinearCode K ι} {I : Finset ι} (hI : IsInfoSet C I) :
    I.card = Module.finrank K C := by
  rw [hI.equiv.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

/-- The canonical codeword `b_a ∈ C` whose restriction to the information set `I` is the unit
vector at `a` (a row of the canonical generator matrix, arXiv:2407.18490, §II.E). -/
noncomputable def infoVec {C : LinearCode K ι} {I : Finset ι} (hI : IsInfoSet C I) (a : I) :
    ι → K :=
  (hI.2 (Pi.single a 1)).choose

omit [Fintype ι] in
theorem infoVec_mem {C : LinearCode K ι} {I : Finset ι} (hI : IsInfoSet C I) (a : I) :
    infoVec hI a ∈ C :=
  (hI.2 (Pi.single a 1)).choose_spec.1

omit [Fintype ι] in
theorem infoVec_apply {C : LinearCode K ι} {I : Finset ι} (hI : IsInfoSet C I) (a i : I) :
    infoVec hI a i = if i = a then 1 else 0 := by
  exact ((hI.2 (Pi.single a 1)).choose_spec.2 i).trans (Pi.single_apply a 1 i)

end LinearCode

/-! ### Puncturing preserves distance; puncturing on information sets -/

section Puncture

variable {r n m : Type*} [Fintype r] [Fintype n] [Fintype m] [DecidableEq r] [DecidableEq n]

omit [Fintype r] [Fintype m] [DecidableEq r] in
private theorem mulVec_punctureIncl_of_mulVec_eq_zero (H : Matrix r n F2) (S : Finset n)
    (H₀ : Matrix m {j // j ∉ S} F2) {x : {j // j ∉ S} → F2}
    (hx : punctureAugment H S H₀ *ᵥ x = 0) : H *ᵥ (punctureIncl S *ᵥ x) = 0 := by
  funext i
  have h := congrFun hx (Sum.inl i)
  rw [Matrix.mulVec_mulVec, mul_punctureIncl]
  simpa [punctureAugment, Matrix.mulVec, Matrix.fromRows_apply_inl] using h

omit [DecidableEq n] in
private theorem hammingNorm_punctureIncl_mulVec [DecidableEq n] (S : Finset n)
    (x : {j // j ∉ S} → F2) : hammingNorm (punctureIncl S *ᵥ x) = hammingNorm x := by
  classical
  unfold hammingNorm
  rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
  congr 1
  ext i
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk, punctureIncl_mulVec]
  constructor
  · intro h
    by_cases hi : i ∈ S
    · simp [hi] at h
    · exact ⟨⟨i, hi⟩, by simpa [hi] using h, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    simpa [j.property] using hj

omit [Fintype r] [DecidableEq r] in
/-- `γ₁` is injective: extension by zero. -/
private theorem punctureIncl_mulVec_eq_zero {S : Finset n} {x : {j // j ∉ S} → F2}
    (h : punctureIncl S *ᵥ x = 0) : x = 0 := by
  funext j
  have := congrFun h j.val
  rw [punctureIncl_mulVec] at this
  simpa [j.property] using this

omit [Fintype r] [Fintype m] [DecidableEq r] in
/-- **Puncturing and augmenting never decrease the distance** (arXiv:2407.18490, §II.E): every
nonzero codeword of `ker H^{S,+H₀}`, extended by zero on `S`, is a nonzero codeword of `ker H` of
the same weight. The source states this for `S` inside the information bits; it holds for every
`S`, and the restriction to information bits is what keeps the dimension under control
(`finrank_ofCheck_puncture_add_card`). -/
theorem minDist_le_minDist_punctureAugment (H : Matrix r n F2) (S : Finset n)
    (H₀ : Matrix m {j // j ∉ S} F2) :
    ClassicalCode.minDist (LinearCode.ofCheck H : Set (n → F2)) ≤
      ClassicalCode.minDist (LinearCode.ofCheck (punctureAugment H S H₀) :
        Set ({j // j ∉ S} → F2)) := by
  refine ENat.forall_natCast_le_iff_le.1 fun d hd => ?_
  rw [LinearCode.natCast_le_minDist_iff] at hd ⊢
  intro x hx hx0
  have hy := hd (punctureIncl S *ᵥ x)
    (LinearCode.mem_ofCheck.2 (mulVec_punctureIncl_of_mulVec_eq_zero H S H₀
      (LinearCode.mem_ofCheck.1 hx)))
    (fun h => hx0 (punctureIncl_mulVec_eq_zero h))
  rwa [hammingNorm_punctureIncl_mulVec] at hy

omit [Fintype r] [DecidableEq r] in
/-- **Puncturing on information bits** (arXiv:2407.18490, §II.E). If `S ⊆ I` and `I` is an
information set of `ker H`, then `I ∖ S` is an information set of the punctured code
`ker H|_{n ∖ S}`. -/
theorem LinearCode.IsInfoSet.puncture {H : Matrix r n F2} {I S : Finset n}
    (hI : (LinearCode.ofCheck H).IsInfoSet I) (hSI : S ⊆ I) :
    (LinearCode.ofCheck (H.submatrix id Subtype.val)).IsInfoSet (I.subtype (· ∉ S)) := by
  constructor
  · intro x hx hxI
    have hHx : H *ᵥ (punctureIncl S *ᵥ x) = 0 := by
      rw [Matrix.mulVec_mulVec, mul_punctureIncl]
      exact LinearCode.mem_ofCheck.1 hx
    have hy := hI.1 _ (LinearCode.mem_ofCheck.2 hHx) fun i hi => by
      rw [punctureIncl_mulVec]
      split_ifs with hiS
      · rfl
      · exact hxI ⟨i, hiS⟩ (Finset.mem_subtype.2 hi)
    exact punctureIncl_mulVec_eq_zero hy
  · intro v
    let w : I → F2 := fun i => if h : i.val ∈ S then 0 else v
        ⟨⟨i.val, h⟩, Finset.mem_subtype.2 i.property⟩
    obtain ⟨c, hc, hcw⟩ := hI.2 w
    have hcS : ∀ j ∈ S, c j = 0 := fun j hj => by
      have := hcw ⟨j, hSI hj⟩
      simpa [w, hj] using this
    refine ⟨c ∘ Subtype.val, LinearCode.mem_ofCheck.2 ?_, ?_⟩
    · have hcomp : c ∘ Subtype.val = (c ᵥ* punctureIncl S : {j // j ∉ S} → F2) := by
        funext j; simp
      have hext : punctureIncl S *ᵥ (c ∘ Subtype.val) = c := by
        funext i
        rw [punctureIncl_mulVec]
        split_ifs with hi
        · exact (hcS i hi).symm
        · rfl
      have := LinearCode.mem_ofCheck.1 hc
      rw [← hext, Matrix.mulVec_mulVec, mul_punctureIncl] at this
      exact this
    · rintro ⟨j, hj⟩
      have hjI : j.val ∈ I := Finset.mem_subtype.1 hj
      have := hcw ⟨j.val, hjI⟩
      simpa [w, j.property] using this

omit [Fintype r] [DecidableEq r] in
/-- **Dimension of a code punctured on information bits** (arXiv:2407.18490, §II.E: "puncturing
on the bits indexed by `S` simply corresponds to removing the logical bits indexed by `S`"):
`dim ker H|_{n ∖ S} + |S| = dim ker H` for `S` inside an information set. -/
theorem finrank_ofCheck_puncture_add_card {H : Matrix r n F2} {I S : Finset n}
    (hI : (LinearCode.ofCheck H).IsInfoSet I) (hSI : S ⊆ I) :
    Module.finrank F2
        (LinearCode.ofCheck (H.submatrix id (Subtype.val : {j // j ∉ S} → n))) + S.card =
      Module.finrank F2 (LinearCode.ofCheck H) := by
  rw [← (hI.puncture hSI).card_eq_finrank, ← hI.card_eq_finrank]
  have h1 : (I.subtype (· ∉ S)).card = (I.filter (· ∉ S)).card :=
    Finset.card_subtype (fun j => j ∉ S) I
  rw [h1, Finset.filter_not, Finset.card_sdiff_of_subset (by simp)]
  have := Finset.card_le_card (show I.filter (· ∈ S) ⊆ I from Finset.filter_subset _ _)
  have h2 : (I.filter (· ∈ S)) = S := by
    ext j; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hSI h, h⟩⟩
  rw [h2] at this ⊢
  omega

end Puncture

/-! ### The canonical logical basis of a hypergraph product code -/

section HGPBasis

variable {rA nA rB nB : Type*} [Fintype rA] [Fintype nA] [Fintype rB] [Fintype nB]
  [DecidableEq rA] [DecidableEq nA] [DecidableEq rB] [DecidableEq nB]

/-- The vector `e_a ⊗ v` on the `nA × nB` block of the hypergraph product, zero on the
`rA × rB` block. With `v ∈ ker B` it is an `X`-logical operator supported on row `a` of the qubit
grid (arXiv:2407.18490, eq. (HGP_canonical_logicals), with the factors exchanged). -/
def hgpLogicalX (rA rB : Type*) (a : nA) (v : nB → F2) : (nA × nB) ⊕ (rA × rB) → F2 :=
  Sum.elim (fun p => if p.1 = a then v p.2 else 0) 0

/-- The vector `u ⊗ e_b` on the `nA × nB` block, zero on the `rA × rB` block. With `u ∈ ker A`
it is a `Z`-logical operator supported on column `b` of the qubit grid. -/
def hgpLogicalZ (rA rB : Type*) (u : nA → F2) (b : nB) : (nA × nB) ⊕ (rA × rB) → F2 :=
  Sum.elim (fun p => if p.2 = b then u p.1 else 0) 0

omit [DecidableEq rA] [DecidableEq nB] in
/-- `e_a ⊗ v` commutes with every `Z`-check when `v ∈ ker B`. -/
theorem hgpHZ_mulVec_hgpLogicalX (A : Matrix rA nA F2) (B : Matrix rB nB F2) (a : nA)
    {v : nB → F2} (hv : B *ᵥ v = 0) : hgpHZ A B *ᵥ hgpLogicalX rA rB a v = 0 := by
  funext ⟨j, i₂⟩
  have hv' := congrFun hv i₂
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hv' ⊢
  rw [Fintype.sum_sum_type]
  simp only [hgpLogicalX, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, add_zero, Fintype.sum_prod_type, hgpHZ_apply_inl]
  rw [Finset.sum_eq_single j]
  · by_cases hj : j = a
    · subst hj; simpa using hv'
    · simp [hj]
  · intro j' _ hj'
    exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hj']
  · intro h; exact absurd (Finset.mem_univ j) h

omit [DecidableEq nA] [DecidableEq rB] in
/-- `u ⊗ e_b` commutes with every `X`-check when `u ∈ ker A`. -/
theorem hgpHX_mulVec_hgpLogicalZ (A : Matrix rA nA F2) (B : Matrix rB nB F2) {u : nA → F2}
    (hu : A *ᵥ u = 0) (b : nB) : hgpHX A B *ᵥ hgpLogicalZ rA rB u b = 0 := by
  funext ⟨i₁, j⟩
  have hu' := congrFun hu i₁
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hu' ⊢
  rw [Fintype.sum_sum_type]
  simp only [hgpLogicalZ, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, add_zero, Fintype.sum_prod_type, hgpHX_apply_inl]
  rw [Finset.sum_comm, Finset.sum_eq_single j]
  · by_cases hj : j = b
    · subst hj; simpa using hu'
    · simp [hj]
  · intro j' _ hj'
    exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hj']
  · intro h; exact absurd (Finset.mem_univ j) h

omit [DecidableEq rA] [DecidableEq rB] in
/-- `(e_a ⊗ v) ⬝ᵥ (u ⊗ e_b) = u a * v b`. -/
theorem hgpLogicalX_dotProduct_hgpLogicalZ (a : nA) (v : nB → F2) (u : nA → F2) (b : nB) :
    hgpLogicalX rA rB a v ⬝ᵥ hgpLogicalZ rA rB u b = u a * v b := by
  rw [dotProduct, Fintype.sum_sum_type]
  simp only [hgpLogicalX, hgpLogicalZ, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, add_zero, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp [mul_comm]
    · intro b' _ hb'; simp [hb']
    · intro h; exact absurd (Finset.mem_univ b) h
  · intro a' _ ha'
    exact Finset.sum_eq_zero fun _ _ => by simp [ha']
  · intro h; exact absurd (Finset.mem_univ a) h

/-- `e_a ⊗ v` with `v ∈ ker B` is an `X`-logical candidate of `CSSCode.hgp A B`. -/
theorem hgpLogicalX_mem_dual_C_Z (A : Matrix rA nA F2) (B : Matrix rB nB F2) (a : nA)
    {v : nB → F2} (hv : v ∈ LinearCode.ofCheck B) :
    hgpLogicalX rA rB a v ∈ (CSSCode.hgp A B).C_Z.dual := by
  rw [CSSCode.hgp, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
  exact hgpHZ_mulVec_hgpLogicalX A B a (LinearCode.mem_ofCheck.1 hv)

/-- `u ⊗ e_b` with `u ∈ ker A` is a `Z`-logical candidate of `CSSCode.hgp A B`. -/
theorem hgpLogicalZ_mem_dual_C_X (A : Matrix rA nA F2) (B : Matrix rB nB F2)
    {u : nA → F2} (hu : u ∈ LinearCode.ofCheck A) (b : nB) :
    hgpLogicalZ rA rB u b ∈ (CSSCode.hgp A B).C_X.dual := by
  rw [CSSCode.hgp, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
  exact hgpHX_mulVec_hgpLogicalZ A B (LinearCode.mem_ofCheck.1 hu) b

variable {A : Matrix rA nA F2} {B : Matrix rB nB F2} {IA : Finset nA} {IB : Finset nB}

/-- The canonical `X`-logical `X̄_{a,b} = e_a ⊗ b^B_b` (arXiv:2407.18490,
eq. (HGP_canonical_logicals)). -/
noncomputable def hgpCanonicalX (_hA : (LinearCode.ofCheck A).IsInfoSet IA)
    (hB : (LinearCode.ofCheck B).IsInfoSet IB) (q : IA × IB) : (nA × nB) ⊕ (rA × rB) → F2 :=
  hgpLogicalX rA rB q.1.val (LinearCode.infoVec hB q.2)

/-- The canonical `Z`-logical `Z̄_{a,b} = b^A_a ⊗ e_b` (arXiv:2407.18490,
eq. (HGP_canonical_logicals)). -/
noncomputable def hgpCanonicalZ (hA : (LinearCode.ofCheck A).IsInfoSet IA)
    (_hB : (LinearCode.ofCheck B).IsInfoSet IB) (q : IA × IB) : (nA × nB) ⊕ (rA × rB) → F2 :=
  hgpLogicalZ rA rB (LinearCode.infoVec hA q.1) q.2.val

theorem hgpCanonicalX_mem (hA : (LinearCode.ofCheck A).IsInfoSet IA)
    (hB : (LinearCode.ofCheck B).IsInfoSet IB) (q : IA × IB) :
    hgpCanonicalX hA hB q ∈ (CSSCode.hgp A B).C_Z.dual :=
  hgpLogicalX_mem_dual_C_Z A B _ (LinearCode.infoVec_mem hB _)

theorem hgpCanonicalZ_mem (hA : (LinearCode.ofCheck A).IsInfoSet IA)
    (hB : (LinearCode.ofCheck B).IsInfoSet IB) (q : IA × IB) :
    hgpCanonicalZ hA hB q ∈ (CSSCode.hgp A B).C_X.dual :=
  hgpLogicalZ_mem_dual_C_X A B (LinearCode.infoVec_mem hA _) _

omit [DecidableEq rA] [DecidableEq rB] in
/-- **Canonical pairing** (arXiv:2407.18490, eq. after (HGP_canonical_logicals)):
`X̄_{a,b} ⬝ᵥ Z̄_{a',b'} = δ_{aa'} δ_{bb'}`. -/
theorem hgp_canonical_dotProduct (hA : (LinearCode.ofCheck A).IsInfoSet IA)
    (hB : (LinearCode.ofCheck B).IsInfoSet IB) (q q' : IA × IB) :
    hgpCanonicalX hA hB q ⬝ᵥ hgpCanonicalZ hA hB q' = if q = q' then 1 else 0 := by
  rw [hgpCanonicalX, hgpCanonicalZ, hgpLogicalX_dotProduct_hgpLogicalZ]
  have h1 := LinearCode.infoVec_apply hA q'.1 q.1
  have h2 := LinearCode.infoVec_apply hB q.2 q'.2
  rw [h1, h2]
  by_cases ha : q.1 = q'.1 <;> by_cases hb : q'.2 = q.2
  · simp [ha, hb, Prod.ext_iff]
  · have : q ≠ q' := fun h => hb (by rw [h])
    simp [ha, hb, this]
  · have : q ≠ q' := fun h => ha (by rw [h])
    simp [ha, hb, this]
  · have : q ≠ q' := fun h => ha (by rw [h])
    simp [ha, hb, this]

/-- **The canonical `X`-logicals are independent modulo the stabilizers**: a combination
`∑ c_q X̄_q` that is an `X`-stabilizer has `c = 0`. -/
theorem hgp_canonical_X_independent (hA : (LinearCode.ofCheck A).IsInfoSet IA)
    (hB : (LinearCode.ofCheck B).IsInfoSet IB) (c : IA × IB → F2)
    (hc : ∑ q, c q • hgpCanonicalX hA hB q ∈ (CSSCode.hgp A B).C_X) : c = 0 := by
  funext q'
  have h := LinearCode.mem_dual.1 (hgpCanonicalZ_mem hA hB q') _ hc
  rw [sum_dotProduct] at h
  simp only [smul_dotProduct, hgp_canonical_dotProduct, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
  exact h

/-- **The canonical `Z`-logicals are independent modulo the stabilizers.** -/
theorem hgp_canonical_Z_independent (hA : (LinearCode.ofCheck A).IsInfoSet IA)
    (hB : (LinearCode.ofCheck B).IsInfoSet IB) (c : IA × IB → F2)
    (hc : ∑ q, c q • hgpCanonicalZ hA hB q ∈ (CSSCode.hgp A B).C_Z) : c = 0 := by
  funext q'
  have h' : (∑ q, c q • hgpCanonicalZ hA hB q) ⬝ᵥ hgpCanonicalX hA hB q' = 0 :=
    LinearCode.mem_dual.1 (hgpCanonicalX_mem hA hB q') _ hc
  rw [dotProduct_comm] at h'
  rw [dotProduct_sum] at h'
  simp only [dotProduct_smul, hgp_canonical_dotProduct, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h'
  exact h'

/-- Every canonical `X`-logical is a nontrivial logical operator. -/
theorem hgpCanonicalX_notMem_C_X (hA : (LinearCode.ofCheck A).IsInfoSet IA)
    (hB : (LinearCode.ofCheck B).IsInfoSet IB) (q : IA × IB) :
    hgpCanonicalX hA hB q ∉ (CSSCode.hgp A B).C_X := by
  intro h
  have := LinearCode.mem_dual.1 (hgpCanonicalZ_mem hA hB q) _ h
  simp [hgp_canonical_dotProduct] at this

/-- Every canonical `Z`-logical is a nontrivial logical operator. -/
theorem hgpCanonicalZ_notMem_C_Z (hA : (LinearCode.ofCheck A).IsInfoSet IA)
    (hB : (LinearCode.ofCheck B).IsInfoSet IB) (q : IA × IB) :
    hgpCanonicalZ hA hB q ∉ (CSSCode.hgp A B).C_Z := by
  intro h
  have := LinearCode.mem_dual.1 (hgpCanonicalX_mem hA hB q) _ h
  rw [dotProduct_comm] at this
  simp [hgp_canonical_dotProduct] at this

/-- **The canonical basis is complete under the full-rank hypothesis** (arXiv:2407.18490,
§III.D.1, "we have assumed that both `H₁` and `H₂` are full rank"): there are
`dim ker A · dim ker B` canonical pairs, and this is the number of logical qubits of
`CSSCode.hgp A B` as soon as `ker Aᵀ = 0` or `ker Bᵀ = 0`. -/
theorem card_canonical_eq_numLogical_hgp (hA : (LinearCode.ofCheck A).IsInfoSet IA)
    (hB : (LinearCode.ofCheck B).IsInfoSet IB)
    (hfull : Module.finrank F2 (LinearCode.ofCheck Aᵀ) = 0 ∨
      Module.finrank F2 (LinearCode.ofCheck Bᵀ) = 0) :
    Fintype.card (IA × IB) = (CSSCode.hgp A B).toStabCode.numLogical := by
  rw [CSSCode.numLogical_hgp, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe,
    hA.card_eq_finrank, hB.card_eq_finrank]
  rcases hfull with h | h <;> simp [h]

/-- **The canonical logical basis of a hypergraph product code** (arXiv:2407.18490, §II.E,
eq. (HGP_canonical_logicals)), under the full-rank hypothesis of §III.D.1. -/
theorem isLogicalBasis_hgpCanonical (hA : (LinearCode.ofCheck A).IsInfoSet IA)
    (hB : (LinearCode.ofCheck B).IsInfoSet IB)
    (hfull : Module.finrank F2 (LinearCode.ofCheck Aᵀ) = 0 ∨
      Module.finrank F2 (LinearCode.ofCheck Bᵀ) = 0) :
    (CSSCode.hgp A B).IsLogicalBasis (hgpCanonicalX hA hB) (hgpCanonicalZ hA hB) :=
  .ofPairing (hgpCanonicalX_mem hA hB) (hgpCanonicalZ_mem hA hB)
    (fun l j => by rw [dotProduct_comm, hgp_canonical_dotProduct]; simp only [eq_comm])
    (card_canonical_eq_numLogical_hgp hA hB hfull)

end HGPBasis
