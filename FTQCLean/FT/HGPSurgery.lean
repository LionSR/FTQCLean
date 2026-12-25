/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.HGP

/-!
# The hypergraph-product ancilla patch for lattice surgery with qLDPC codes

Xu et al., arXiv:2308.08648, SI §IV (Def. *Ancilla Patch*, Prop. `prop:ancilla-patch-params`).

Let `X̄_A` be a minimum-weight `X`-logical operator of a CSS code `Q = ofCheck HX HZ`, with support
`T = supp X̄_A` of size `m_A`. Restricting the `Z`-checks to `T` gives the classical check matrix
`H_Ā` (`restrictToSupport`). The key fact behind the ancilla patch is

* `mem_ker_restrictToSupport_iff`: `ker H_Ā = {0, 𝟏}`;
* `finrank_ker_restrictToSupport`: `ker H_Ā` encodes exactly one bit.

The ancilla patch is the hypergraph product of `H_Ā` with the analogous matrix `H_B̄` of a
minimum-weight `Z`-logical of a second code. In the library convention it is
`CSSCode.hgp H_B̄ H_Ā`, whose `X`-logicals `e_b ⊗ 𝟏` have weight `m_A` and whose `Z`-logicals
`𝟏 ⊗ e_a` have weight `m_B`. When `ker H_B̄ᵀ = 0` (the non-degeneracy hypothesis):

* `numLogical_ancillaPatch`: the ancilla patch encodes one logical qubit;
* `xDistance_ancillaPatch`: its `X`-distance is exactly `m_A`;
* `zDistance_ancillaPatch_le`: its `Z`-distance is at most `m_B`.

**Local fix (dimension of the restricted kernel):** the source's proof says that elements of
`ker H_Ā` "are bit strings of length at most `ker H_Ā`" and concludes `ker H_Ā = {0, 𝟏}` from the
minimality of `X̄_A` alone, without separating a restricted kernel vector that extends to an
`X`-stabilizer from one that extends to a logical operator. The argument formalized here splits a
kernel vector `v ∉ {0, 𝟏}` into `v` and `𝟏 + v`, both of weight less than `m_A`, at least one of
which extends to a nontrivial logical operator. Documented in
`docs/paper-gaps/xu24_hgp_homomorphic_gadgets.tex`.

The matching lower bound on the `Z`-distance follows the source's disjoint-representatives
argument, proved once for any code with one logical qubit:

* `card_le_zDistance_of_disjoint`: pairwise disjoint nontrivial `X`-logicals of a code with one
  logical qubit bound its `Z`-distance from below by their number;
* `card_le_zDistance_ancillaPatch`, `zDistance_ancillaPatch`: `d_Z = m_B`;
* `distance_ancillaPatch`: `d = min(m_A, m_B)`.

The merged patch (Def. *Merged Patch*) is `mergedCode`, with check matrices `mergedHX` and
`mergedHZ` built from the code `Q`, the ancilla patch and the interface checks:

* `mergedHX_mul_mergedHZ_transpose`: the merged stabilizers commute;
* `jointX_mem_mergedCode`, `jointX_mem_mergedCode_restrict`: `X̄_A X̄_C ∈ ⟨S_M⟩`.

The logical count of the merged patch (Prop. `prop:merged-params`) and the dressed distance of the
surgery subsystem code (Thm. `prop:subsystem-distance`) are not formalized here.
-/

open Matrix

namespace HGPSurgery

variable {ι ρX ρZ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρX] [Fintype ρZ]

/-- The classical check matrix `H_Ā`: the `Z`-checks selected by `f`, restricted to the support
`{j | x j ≠ 0}` of `x` (arXiv:2308.08648, SI, Def. *Ancilla Patch*, `S̄_A`). -/
def restrictToSupport {r : Type*} (HZ : Matrix ρZ ι F2) (f : r → ρZ) (x : ι → F2) :
    Matrix r {j // x j ≠ 0} F2 :=
  HZ.submatrix f Subtype.val

omit [Fintype ρZ] in
private theorem f2_ne_zero {a : F2} (h : a ≠ 0) : a = 1 := by
  revert a h; decide

omit [Fintype ρZ] [DecidableEq ι] in
private theorem hammingNorm_extend {x : ι → F2} (v : {j // x j ≠ 0} → F2) :
    hammingNorm (fun i => if h : x i ≠ 0 then v ⟨i, h⟩ else 0) = hammingNorm v := by
  classical
  unfold hammingNorm
  have key : ∀ i, (if h : x i ≠ 0 then v ⟨i, h⟩ else 0) ≠ 0 → x i ≠ 0 :=
    fun i hi h0 => hi (by simp [h0])
  refine Finset.card_bij (fun i hi => ⟨i, key i (Finset.mem_filter.1 hi).2⟩) ?_ ?_ ?_
  · intro i hi
    have hi' := (Finset.mem_filter.1 hi).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [key i hi'] using hi'
  · intro i _ j _ h; exact congrArg Subtype.val h
  · intro j hj
    refine ⟨j.val, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [j.property] using (Finset.mem_filter.1 hj).2

omit [Fintype ρZ] in
private theorem hammingNorm_lt_card {κ : Type*} [Fintype κ] {v : κ → F2} {j : κ} (hj : v j = 0) :
    hammingNorm v < Fintype.card κ := by
  classical
  unfold hammingNorm
  rw [← Finset.card_univ]
  exact Finset.card_lt_card (Finset.filter_ssubset.2 ⟨j, Finset.mem_univ _, by simp [hj]⟩)

omit [Fintype ρZ] [DecidableEq ι] in
private theorem hammingNorm_eq_card_support (x : ι → F2) :
    hammingNorm x = Fintype.card {j // x j ≠ 0} := by
  classical
  unfold hammingNorm
  rw [Fintype.card_subtype]

omit [DecidableEq ι] in
/-- **The restricted kernel is `{0, 𝟏}`** (arXiv:2308.08648, SI, proof of
Prop. `prop:ancilla-patch-params`, corrected as in the module docstring). Let `x` be a
minimum-weight `X`-logical operator of `ofCheck HX HZ h`, and let `f` select `Z`-checks
containing every check that meets `supp x`. Then a vector on `supp x` lies in the kernel of the
restricted check matrix exactly when it is `0` or `𝟏`. -/
theorem mem_ker_restrictToSupport_iff (HX : Matrix ρX ι F2) (HZ : Matrix ρZ ι F2)
    (h : HX * HZᵀ = 0) {x : ι → F2} (hx : x ∈ (CSSCode.ofCheck HX HZ h).C_Z.dual)
    (hxX : x ∉ (CSSCode.ofCheck HX HZ h).C_X)
    (hmin : ∀ y ∈ (CSSCode.ofCheck HX HZ h).C_Z.dual, y ∉ (CSSCode.ofCheck HX HZ h).C_X →
      hammingNorm x ≤ hammingNorm y)
    {r : Type*} (f : r → ρZ) (hf : ∀ i, (∃ j, x j ≠ 0 ∧ HZ i j ≠ 0) → ∃ k, f k = i)
    (v : {j // x j ≠ 0} → F2) :
    restrictToSupport HZ f x *ᵥ v = 0 ↔ v = 0 ∨ v = 1 := by
  classical
  have hHx : HZ *ᵥ x = 0 := by
    rw [CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck] at hx
    exact hx
  have hdual : ∀ y : ι → F2, HZ *ᵥ y = 0 → y ∈ (CSSCode.ofCheck HX HZ h).C_Z.dual := by
    intro y hy
    rw [CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
    exact hy
  -- the restricted product is the full product against the extension by zero
  have hext : ∀ (w : {j // x j ≠ 0} → F2) (i : ρZ),
      (HZ *ᵥ fun j => if hj : x j ≠ 0 then w ⟨j, hj⟩ else 0) i =
        ∑ j : {j // x j ≠ 0}, HZ i j.val * w j := by
    intro w i
    simp only [Matrix.mulVec, dotProduct, mul_dite, mul_zero]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun j => x j ≠ 0)]
    rw [Finset.sum_eq_zero (s := Finset.univ)
      (fun (j : {j // ¬ x j ≠ 0}) _ => by simp [show ¬ x j.val ≠ 0 from j.property]), add_zero]
    exact Finset.sum_congr rfl fun j _ => by simp [j.property]
  constructor
  · intro hv
    set y : ι → F2 := fun j => if hj : x j ≠ 0 then v ⟨j, hj⟩ else 0 with hy_def
    have hHy : HZ *ᵥ y = 0 := by
      funext i
      rw [hext]
      by_cases hi : ∃ j, x j ≠ 0 ∧ HZ i j ≠ 0
      · obtain ⟨k, rfl⟩ := hf i hi
        exact congrFun hv k
      · simp only [not_exists, not_and, not_not] at hi
        exact Finset.sum_eq_zero fun j _ => by rw [hi j.val j.property, zero_mul]
    by_contra hne
    obtain ⟨hv0, hv1⟩ := not_or.1 hne
    obtain ⟨j₁, hj₁⟩ : ∃ j, v j ≠ 0 := Function.ne_iff.1 hv0
    obtain ⟨j₀, hj₀⟩ : ∃ j, v j ≠ 1 := Function.ne_iff.1 hv1
    have hj₀' : v j₀ = 0 := by
      by_contra h0; exact hj₀ (f2_ne_zero h0)
    have hxy : x + y = fun j => if hj : x j ≠ 0 then (1 + v) ⟨j, hj⟩ else 0 := by
      funext j
      simp only [Pi.add_apply, hy_def]
      split_ifs with hj
      · simp [f2_ne_zero hj]
      · simp [not_not.1 hj]
    have hwy : hammingNorm y < hammingNorm x := by
      rw [hy_def, hammingNorm_extend, hammingNorm_eq_card_support x]
      exact hammingNorm_lt_card hj₀'
    have hwxy : hammingNorm (x + y) < hammingNorm x := by
      rw [hxy, hammingNorm_extend, hammingNorm_eq_card_support x]
      refine hammingNorm_lt_card (j := j₁) ?_
      simp only [Pi.add_apply, Pi.one_apply, f2_ne_zero hj₁]; decide
    by_cases hyX : y ∈ (CSSCode.ofCheck HX HZ h).C_X
    · have hxyX : x + y ∉ (CSSCode.ofCheck HX HZ h).C_X := fun hm => hxX (by
        simpa using (CSSCode.ofCheck HX HZ h).C_X.sub_mem hm hyX)
      have := hmin (x + y) (hdual _ (by rw [Matrix.mulVec_add, hHx, hHy, add_zero])) hxyX
      omega
    · have := hmin y (hdual _ hHy) hyX
      omega
  · rintro (rfl | rfl)
    · exact Matrix.mulVec_zero _
    · funext k
      have h1 := hext 1 (f k)
      have hx1 : (fun j => if hj : x j ≠ 0 then (1 : {j // x j ≠ 0} → F2) ⟨j, hj⟩ else 0) = x := by
        funext j
        split_ifs with hj
        · exact (f2_ne_zero hj).symm
        · exact (not_not.1 hj).symm
      rw [hx1, hHx] at h1
      simpa [restrictToSupport, Matrix.mulVec, dotProduct] using h1.symm

omit [DecidableEq ι] in
/-- **The restricted classical code encodes one bit** (arXiv:2308.08648, SI, proof of
Prop. `prop:ancilla-patch-params`: "`ker H_Ā` and `ker H_B̄` encode `k_A = k_B = 1` bit"). -/
theorem finrank_ker_restrictToSupport (HX : Matrix ρX ι F2) (HZ : Matrix ρZ ι F2)
    (h : HX * HZᵀ = 0) {x : ι → F2} (hx : x ∈ (CSSCode.ofCheck HX HZ h).C_Z.dual)
    (hxX : x ∉ (CSSCode.ofCheck HX HZ h).C_X)
    (hmin : ∀ y ∈ (CSSCode.ofCheck HX HZ h).C_Z.dual, y ∉ (CSSCode.ofCheck HX HZ h).C_X →
      hammingNorm x ≤ hammingNorm y)
    {r : Type*} (f : r → ρZ) (hf : ∀ i, (∃ j, x j ≠ 0 ∧ HZ i j ≠ 0) → ∃ k, f k = i) :
    Module.finrank F2 (LinearCode.ofCheck (restrictToSupport HZ f x)) = 1 := by
  classical
  have hne : Nonempty {j // x j ≠ 0} := by
    by_contra h0
    rw [not_nonempty_iff] at h0
    have : x = 0 := funext fun j => by by_contra hj; exact h0.false ⟨j, hj⟩
    exact hxX (this ▸ Submodule.zero_mem _)
  have hspan : LinearCode.ofCheck (restrictToSupport HZ f x) =
      Submodule.span F2 {(1 : {j // x j ≠ 0} → F2)} := by
    ext v
    rw [LinearCode.mem_ofCheck, mem_ker_restrictToSupport_iff HX HZ h hx hxX hmin f hf,
      Submodule.mem_span_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, zero_smul _ _⟩
      · exact ⟨1, one_smul _ _⟩
    · rintro ⟨a, rfl⟩
      rcases (by decide : ∀ a : F2, a = 0 ∨ a = 1) a with rfl | rfl
      · left; exact zero_smul _ _
      · right; exact one_smul _ _
  rw [hspan, finrank_span_singleton]
  intro h1
  obtain ⟨j⟩ := hne
  exact one_ne_zero (congrFun h1 j)

/-! ### Parameters of the ancilla patch -/

variable {rA mA rB mB : Type*} [Fintype rA] [Fintype mA] [Fintype rB] [Fintype mB]
  [DecidableEq rA] [DecidableEq mA] [DecidableEq rB] [DecidableEq mB]

/-- **The non-degenerate ancilla patch encodes one logical qubit** (arXiv:2308.08648, SI,
Prop. `prop:ancilla-patch-params`). If `ker H_Ā` and `ker H_B̄` are one-dimensional and
`ker H_B̄ᵀ = 0`, the hypergraph product `CSSCode.hgp H_B̄ H_Ā` has `k = 1`. -/
theorem numLogical_ancillaPatch (HA : Matrix rA mA F2) (HB : Matrix rB mB F2)
    (hA : Module.finrank F2 (LinearCode.ofCheck HA) = 1)
    (hB : Module.finrank F2 (LinearCode.ofCheck HB) = 1)
    (hBt : LinearCode.ofCheck HBᵀ = ⊥) :
    (CSSCode.hgp HB HA).toStabCode.numLogical = 1 := by
  rw [CSSCode.numLogical_hgp, hA, hB, hBt, finrank_bot]
  simp

/-- **`X`-distance of the ancilla patch** (arXiv:2308.08648, SI, Prop. `prop:ancilla-patch-params`,
`X` half). If `ker H_Ā = span {𝟏}` on `m_A` bits and `ker H_B̄ᵀ = 0`, then
`CSSCode.hgp H_B̄ H_Ā` has `X`-distance `m_A`, attained by `e_b ⊗ 𝟏`, provided `ker H_B̄ ≠ 0`. -/
theorem xDistance_ancillaPatch (HA : Matrix rA mA F2) (HB : Matrix rB mB F2)
    (hA : ∀ v, HA *ᵥ v = 0 ↔ v = 0 ∨ v = 1) (hBt : LinearCode.ofCheck HBᵀ = ⊥)
    (hB : LinearCode.ofCheck HB ≠ ⊥) [Nonempty mA] :
    (CSSCode.hgp HB HA).xDistance = Fintype.card mA := by
  have hdist : ClassicalCode.minDist (LinearCode.ofCheck HA : Set (mA → F2)) =
      Fintype.card mA := by
    refine le_antisymm ?_ ?_
    · have h1 : (1 : mA → F2) ∈ LinearCode.ofCheck HA :=
        LinearCode.mem_ofCheck.2 ((hA 1).2 (Or.inr rfl))
      have hne : (1 : mA → F2) ≠ 0 := by
        intro h0; obtain ⟨j⟩ := ‹Nonempty mA›; exact one_ne_zero (congrFun h0 j)
      refine (ClassicalCode.minDist_le_hammingDist (C := (LinearCode.ofCheck HA : Set _))
        h1 (Submodule.zero_mem _) hne).trans ?_
      classical
      rw [hammingDist_zero_right]
      unfold hammingNorm
      simp
    · refine ENat.forall_natCast_le_iff_le.1 fun d hd => ?_
      rw [LinearCode.natCast_le_minDist_iff]
      intro v hv hv0
      rcases (hA v).1 (LinearCode.mem_ofCheck.1 hv) with rfl | rfl
      · exact absurd rfl hv0
      · classical
        have : hammingNorm (1 : mA → F2) = Fintype.card mA := by
          unfold hammingNorm; simp
        rw [this]
        exact_mod_cast hd
  refine le_antisymm ?_ ?_
  · rw [← hdist]
    have hAne : LinearCode.ofCheck HB ≠ ⊥ := hB
    exact CSSCode.xDistance_hgp_le_right HB HA hAne
  · have := CSSCode.min_minDist_le_xDistance_hgp HB HA
    rwa [hBt, LinearCode.minDist_bot, min_top_right, hdist] at this

/-- **`Z`-distance of the ancilla patch, upper bound**: the `Z`-logical `𝟏 ⊗ e_a` has weight
`m_B`, so the `Z`-distance of `CSSCode.hgp H_B̄ H_Ā` is at most the distance of `ker H_B̄`
whenever `ker H_Ā ≠ 0` (arXiv:2308.08648, SI, Prop. `prop:ancilla-patch-params`: "minimal weight
representatives of `Z̄` are given by `Z` supported on rows"). -/
theorem zDistance_ancillaPatch_le (HA : Matrix rA mA F2) (HB : Matrix rB mB F2)
    (hA : LinearCode.ofCheck HA ≠ ⊥) :
    (CSSCode.hgp HB HA).zDistance ≤
      ClassicalCode.minDist (LinearCode.ofCheck HB : Set (mB → F2)) :=
  CSSCode.zDistance_hgp_le_left HB HA hA

/-! ### The disjoint-representatives argument -/

section Disjoint

variable {ι : Type*} [Fintype ι]

/-- **One logical qubit.** If a CSS code encodes one logical qubit, every `X`-logical candidate
`x ∈ C_Z^⊥ ∖ C_X` spans `C_Z^⊥` together with the `X`-stabilizers. -/
theorem sup_span_eq_dual_of_numLogical_eq_one (C : CSSCode ι)
    (hk : C.toStabCode.numLogical = 1) {x : ι → F2} (hx : x ∈ C.C_Z.dual) (hxX : x ∉ C.C_X) :
    C.C_X ⊔ Submodule.span F2 {x} = C.C_Z.dual := by
  have hle : C.C_X ⊔ Submodule.span F2 {x} ≤ C.C_Z.dual :=
    sup_le C.orth ((Submodule.span_singleton_le_iff_mem _ _).2 hx)
  have hlt : C.C_X < C.C_X ⊔ Submodule.span F2 {x} := by
    refine lt_of_le_of_ne le_sup_left fun h => hxX ?_
    rw [h]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)
  have h1 := Submodule.finrank_lt_finrank_of_lt hlt
  have h2 := C.numLogical_toStabCode_add
  have h3 := LinearCode.finrank_dual_add_finrank C.C_Z
  refine Submodule.eq_of_le_of_finrank_le hle ?_
  omega

/-- In a code with one logical qubit, every nontrivial `Z`-logical operator anticommutes with
every nontrivial `X`-logical operator. -/
theorem dotProduct_ne_zero_of_numLogical_eq_one (C : CSSCode ι)
    (hk : C.toStabCode.numLogical = 1) {x : ι → F2} (hx : x ∈ C.C_Z.dual) (hxX : x ∉ C.C_X)
    {z : ι → F2} (hz : z ∈ C.C_X.dual) (hzZ : z ∉ C.C_Z) : x ⬝ᵥ z ≠ 0 := by
  intro h0
  apply hzZ
  rw [← LinearCode.dual_dual C.C_Z, LinearCode.mem_dual]
  intro y hy
  rw [← sup_span_eq_dual_of_numLogical_eq_one C hk hx hxX, Submodule.mem_sup] at hy
  obtain ⟨c, hc, s, hs, rfl⟩ := hy
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hs
  rw [add_dotProduct, smul_dotProduct, h0, smul_zero, LinearCode.mem_dual.1 hz c hc, zero_add]

/-- **Disjoint representatives bound the `Z`-distance** (arXiv:2308.08648, SI, proof of
Prop. `prop:ancilla-patch-params`, last paragraph). If a CSS code encodes one logical qubit and
has nontrivial `X`-logical operators `x b`, `b ∈ κ`, with pairwise disjoint supports, then every
nontrivial `Z`-logical operator meets each of them, so the `Z`-distance is at least `|κ|`. -/
theorem card_le_zDistance_of_disjoint (C : CSSCode ι) (hk : C.toStabCode.numLogical = 1)
    {κ : Type*} [Fintype κ] (x : κ → ι → F2) (hx : ∀ b, x b ∈ C.C_Z.dual)
    (hxX : ∀ b, x b ∉ C.C_X) (hdisj : ∀ b b' i, x b i ≠ 0 → x b' i ≠ 0 → b = b') :
    (Fintype.card κ : ℕ∞) ≤ C.zDistance := by
  classical
  rw [CSSCode.le_zDistance_iff]
  intro z hz hw
  by_contra hzZ
  have hex : ∀ b, ∃ i, x b i ≠ 0 ∧ z i ≠ 0 := by
    intro b
    have h := dotProduct_ne_zero_of_numLogical_eq_one C hk (hx b) (hxX b) hz hzZ
    by_contra hne
    push Not at hne
    apply h
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : x b i = 0
    · rw [hi, zero_mul]
    · rw [hne i hi, mul_zero]
  choose f hf using hex
  have hinj : Function.Injective f := fun b b' h =>
    hdisj b b' (f b) (hf b).1 (h ▸ (hf b').1)
  have hle : Fintype.card κ ≤ hammingNorm z := by
    unfold hammingNorm
    rw [← Finset.card_univ]
    refine Finset.card_le_card_of_injOn f (by intro b _; simp [(hf b).2]) hinj.injOn
  omega

end Disjoint

/-! ### `Z`-distance of the ancilla patch -/

/-- The `X`-logical `e_b ⊗ 𝟏` of the ancilla patch `CSSCode.hgp H_B̄ H_Ā`: the column `b` of the
`m_B × m_A` block (the source's `∏_{k ∈ [m_A]} X_{(k, b)}`). -/
def xRep (b : mB) : (mB × mA) ⊕ (rB × rA) → F2 :=
  Sum.elim (fun p => if p.1 = b then 1 else 0) 0

/-- The `Z`-logical `𝟏 ⊗ e_a` of the ancilla patch: the row `a` of the `m_B × m_A` block (the
source's `∏_{ℓ ∈ [m_B]} Z_{(a, ℓ)}`). -/
def zRep (a : mA) : (mB × mA) ⊕ (rB × rA) → F2 :=
  Sum.elim (fun p => if p.2 = a then 1 else 0) 0

omit [DecidableEq rA] [DecidableEq rB] in
theorem xRep_dotProduct_zRep (b : mB) (a : mA) :
    (xRep (rA := rA) (rB := rB) b : _ → F2) ⬝ᵥ zRep a = 1 := by
  classical
  simp only [dotProduct, xRep, zRep, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single b, Finset.sum_eq_single a]
  · simp
  · intro a' _ ha'; simp [ha']
  · simp
  · intro b' _ hb'
    exact Finset.sum_eq_zero fun a' _ => by simp [hb']
  · simp

/-- `e_b ⊗ 𝟏` lies in `ker H_Z` when `𝟏 ∈ ker H_Ā`. -/
theorem xRep_mem (HA : Matrix rA mA F2) (HB : Matrix rB mB F2) (hA1 : HA *ᵥ 1 = 0) (b : mB) :
    xRep b ∈ (CSSCode.hgp HB HA).C_Z.dual := by
  rw [CSSCode.hgp, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
  funext ⟨j₁, i₂⟩
  have h := congrFun hA1 i₂
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply] at h
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, xRep,
    Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero,
    hgpHZ_apply_inl]
  rw [Finset.sum_eq_single j₁]
  · by_cases hj : j₁ = b
    · subst hj; simpa using h
    · simp [hj]
  · intro j _ hj; simp [Ne.symm hj]
  · simp

/-- `𝟏 ⊗ e_a` lies in `ker H_X` when `𝟏 ∈ ker H_B̄`. -/
theorem zRep_mem (HA : Matrix rA mA F2) (HB : Matrix rB mB F2) (hB1 : HB *ᵥ 1 = 0) (a : mA) :
    zRep a ∈ (CSSCode.hgp HB HA).C_X.dual := by
  rw [CSSCode.hgp, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
  funext ⟨i₁, j₂⟩
  have h := congrFun hB1 i₁
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply] at h
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, zRep,
    Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero,
    hgpHX_apply_inl]
  by_cases hj : j₂ = a
  · subst hj
    refine Eq.trans (Finset.sum_congr rfl fun j₁ _ => ?_) h
    rw [Finset.sum_eq_single j₂]
    · simp
    · intro j _ hj'; simp [Ne.symm hj']
    · simp
  · refine Finset.sum_eq_zero fun j₁ _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases hj' : j₂ = j
    · subst hj'; simp [hj]
    · simp [hj']

/-- **`Z`-distance of the ancilla patch, lower bound** (arXiv:2308.08648, SI,
Prop. `prop:ancilla-patch-params`, by the source's disjoint-representatives argument): if
`𝟏 ∈ ker H_Ā`, `𝟏 ∈ ker H_B̄`, and the patch encodes one logical qubit, then the `m_B` columns
`e_b ⊗ 𝟏` are disjoint nontrivial `X`-logicals, so the `Z`-distance is at least `m_B`. -/
theorem card_le_zDistance_ancillaPatch (HA : Matrix rA mA F2) (HB : Matrix rB mB F2)
    (hA1 : HA *ᵥ 1 = 0) (hB1 : HB *ᵥ 1 = 0) (hk : (CSSCode.hgp HB HA).toStabCode.numLogical = 1)
    [Nonempty mA] :
    (Fintype.card mB : ℕ∞) ≤ (CSSCode.hgp HB HA).zDistance := by
  obtain ⟨a⟩ := ‹Nonempty mA›
  refine card_le_zDistance_of_disjoint _ hk xRep (xRep_mem HA HB hA1) (fun b hb => ?_) ?_
  · have h := LinearCode.mem_dual.1 (zRep_mem HA HB hB1 a) _ hb
    rw [xRep_dotProduct_zRep] at h
    exact one_ne_zero h
  · intro b b' p hb hb'
    rcases p with ⟨j, i⟩ | q
    · simp only [xRep, Sum.elim_inl, ne_eq, ite_eq_right_iff, Classical.not_imp] at hb hb'
      exact hb.1.symm.trans hb'.1
    · simp [xRep] at hb

/-- The classical distance of a check matrix with kernel `{0, 𝟏}` is the length. -/
theorem minDist_ofCheck_eq_card {r m : Type*} [Fintype m] [Nonempty m] (H : Matrix r m F2)
    (hH : ∀ v, H *ᵥ v = 0 ↔ v = 0 ∨ v = 1) :
    ClassicalCode.minDist (LinearCode.ofCheck H : Set (m → F2)) = Fintype.card m := by
  classical
  have hw : hammingNorm (1 : m → F2) = Fintype.card m := by unfold hammingNorm; simp
  refine le_antisymm ?_ ?_
  · have h1 : (1 : m → F2) ∈ LinearCode.ofCheck H :=
      LinearCode.mem_ofCheck.2 ((hH 1).2 (Or.inr rfl))
    have hne : (1 : m → F2) ≠ 0 := by
      intro h0; obtain ⟨j⟩ := ‹Nonempty m›; exact one_ne_zero (congrFun h0 j)
    refine (ClassicalCode.minDist_le_hammingDist (C := (LinearCode.ofCheck H : Set _))
      h1 (Submodule.zero_mem _) hne).trans ?_
    rw [hammingDist_zero_right, hw]
  · refine ENat.forall_natCast_le_iff_le.1 fun d hd => ?_
    rw [LinearCode.natCast_le_minDist_iff]
    intro v hv hv0
    rcases (hH v).1 (LinearCode.mem_ofCheck.1 hv) with rfl | rfl
    · exact absurd rfl hv0
    · rw [hw]; exact_mod_cast hd

/-- A check matrix with kernel `{0, 𝟏}` defines a one-dimensional code. -/
theorem finrank_ofCheck_eq_one {r m : Type*} [Fintype m] [Nonempty m] (H : Matrix r m F2)
    (hH : ∀ v, H *ᵥ v = 0 ↔ v = 0 ∨ v = 1) : Module.finrank F2 (LinearCode.ofCheck H) = 1 := by
  have hspan : LinearCode.ofCheck H = Submodule.span F2 {(1 : m → F2)} := by
    ext v
    rw [LinearCode.mem_ofCheck, hH, Submodule.mem_span_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, zero_smul _ _⟩
      · exact ⟨1, one_smul _ _⟩
    · rintro ⟨a, rfl⟩
      rcases F2.eq_zero_or_eq_one a with rfl | rfl
      · left; exact zero_smul _ _
      · right; exact one_smul _ _
  rw [hspan, finrank_span_singleton]
  intro h1
  obtain ⟨j⟩ := ‹Nonempty m›
  exact one_ne_zero (congrFun h1 j)

/-- **`Z`-distance of the non-degenerate ancilla patch** (arXiv:2308.08648, SI,
Prop. `prop:ancilla-patch-params`, `Z` half): `d_Z = m_B = |Z̄_B|`. -/
theorem zDistance_ancillaPatch (HA : Matrix rA mA F2) (HB : Matrix rB mB F2)
    (hA : ∀ v, HA *ᵥ v = 0 ↔ v = 0 ∨ v = 1) (hB : ∀ v, HB *ᵥ v = 0 ↔ v = 0 ∨ v = 1)
    (hBt : LinearCode.ofCheck HBᵀ = ⊥) [Nonempty mA] [Nonempty mB] :
    (CSSCode.hgp HB HA).zDistance = Fintype.card mB := by
  refine le_antisymm ?_ ?_
  · rw [← minDist_ofCheck_eq_card HB hB]
    refine zDistance_ancillaPatch_le HA HB fun h => ?_
    have h1 : (1 : mA → F2) ∈ LinearCode.ofCheck HA :=
      LinearCode.mem_ofCheck.2 ((hA 1).2 (Or.inr rfl))
    rw [h] at h1
    obtain ⟨j⟩ := ‹Nonempty mA›
    exact one_ne_zero (congrFun ((Submodule.mem_bot F2).1 h1) j)
  · exact card_le_zDistance_ancillaPatch HA HB ((hA 1).2 (Or.inr rfl)) ((hB 1).2 (Or.inr rfl))
      (numLogical_ancillaPatch HA HB (finrank_ofCheck_eq_one HA hA)
        (finrank_ofCheck_eq_one HB hB) hBt)

/-- **Distance of the non-degenerate ancilla patch** (arXiv:2308.08648, SI,
Prop. `prop:ancilla-patch-params`): `d = min(|X̄_A|, |Z̄_B|) = min(m_A, m_B)`. -/
theorem distance_ancillaPatch (HA : Matrix rA mA F2) (HB : Matrix rB mB F2)
    (hA : ∀ v, HA *ᵥ v = 0 ↔ v = 0 ∨ v = 1) (hB : ∀ v, HB *ᵥ v = 0 ↔ v = 0 ∨ v = 1)
    (hBt : LinearCode.ofCheck HBᵀ = ⊥) [Nonempty mA] [Nonempty mB] :
    (CSSCode.hgp HB HA).toStabCode.distance = min (Fintype.card mA : ℕ∞) (Fintype.card mB) := by
  have hB0 : LinearCode.ofCheck HB ≠ ⊥ := by
    intro h
    have h1 : (1 : mB → F2) ∈ LinearCode.ofCheck HB :=
      LinearCode.mem_ofCheck.2 ((hB 1).2 (Or.inr rfl))
    rw [h] at h1
    obtain ⟨j⟩ := ‹Nonempty mB›
    exact one_ne_zero (congrFun ((Submodule.mem_bot F2).1 h1) j)
  rw [CSSCode.distance_toStabCode, xDistance_ancillaPatch HA HB hA hBt hB0,
    zDistance_ancillaPatch HA HB hA hB hBt]

/-! ### The merged patch -/

section Merged

/-- The qubits of the merged patch (arXiv:2308.08648, SI, Def. *Merged Patch*): the qubits `ι` of
the `A` code, the qubits `(m_B × m_A) ⊕ (r_B × r_Ā)` of the ancilla patch `CSSCode.hgp H_B̄ H_Ā`,
and the interface qubits `T ≅ [r_Ā]`, one for each row of `H_Ā`. -/
abbrev MergedQubit (ι rA mA rB mB : Type*) := ι ⊕ (((mB × mA) ⊕ (rB × rA)) ⊕ rA)

/-- The `X`-checks of the `(A, ℓ)`-merged patch (arXiv:2308.08648, SI, Def. *Merged Patch*): the
`X`-checks of `A` (eq. `A-merged-stabilizers-5`), the `X`-checks `S_C^X` of the ancilla patch
(eq. `A-merged-stabilizers-6`), and for each `i ∈ [m_A]` the interface check
`S^X_{T,i} = X_{e(i)} X_{(ℓ, i)} ∏_j X_{T(j)}^{H_Ā[j,i]}` (eq. `A-merged-stabilizers-T`). Here
`e : [m_A] → ι` places the support of `X̄_A` inside the `A` code. -/
def mergedHX (HX : Matrix ρX ι F2) (HA : Matrix rA mA F2) (HB : Matrix rB mB F2) (e : mA → ι)
    (ℓ : mB) : Matrix (ρX ⊕ ((rB × mA) ⊕ mA)) (MergedQubit ι rA mA rB mB) F2 :=
  Matrix.of fun
    | .inl a, .inl q => HX a q
    | .inl _, .inr _ => 0
    | .inr (.inl _), .inl _ => 0
    | .inr (.inl p), .inr (.inl q) => hgpHX HB HA p q
    | .inr (.inl _), .inr (.inr _) => 0
    | .inr (.inr i), .inl q => if q = e i then 1 else 0
    | .inr (.inr i), .inr (.inl q) => if q = .inl (ℓ, i) then 1 else 0
    | .inr (.inr i), .inr (.inr t) => HA t i

/-- The `Z`-checks of the `(A, ℓ)`-merged patch (arXiv:2308.08648, SI, Def. *Merged Patch*): for
each row `j` of `H_Ā` the selected `A` check times `Z_{T(j)}` (eq. `A-merged-stabilizers-2`);
the `Z`-checks `s^Z_{C,(b,j)}` of the ancilla patch, times `Z_{T(j)}` when `b = ℓ`
(eqs. `A-merged-stabilizers-3`, `A-merged-stabilizers-4`); and the `Z`-checks of `A` outside the
range of `f` (eq. `A-merged-stabilizers-5`). -/
def mergedHZ (HZ : Matrix ρZ ι F2) (HA : Matrix rA mA F2) (HB : Matrix rB mB F2) (f : rA → ρZ)
    (ℓ : mB) :
    Matrix (rA ⊕ ((mB × rA) ⊕ {k : ρZ // ∀ j, f j ≠ k})) (MergedQubit ι rA mA rB mB) F2 :=
  Matrix.of fun
    | .inl j, .inl q => HZ (f j) q
    | .inl _, .inr (.inl _) => 0
    | .inl j, .inr (.inr t) => if t = j then 1 else 0
    | .inr (.inl _), .inl _ => 0
    | .inr (.inl p), .inr (.inl q) => hgpHZ HB HA p q
    | .inr (.inl p), .inr (.inr t) => if p.1 = ℓ ∧ p.2 = t then 1 else 0
    | .inr (.inr k), .inl q => HZ k.val q
    | .inr (.inr _), .inr _ => 0

omit [Fintype ρX] [Fintype ρZ] in
/-- **The stabilizers of the merged patch commute** (arXiv:2308.08648, SI,
Prop. `prop:merged-params`, first part). The hypotheses say that `H_Ā` is the restriction of the
selected checks `f` of `A` to the support `e`, and that the checks outside the range of `f` do not
meet the support. -/
theorem mergedHX_mul_mergedHZ_transpose (HX : Matrix ρX ι F2) (HZ : Matrix ρZ ι F2)
    (h : HX * HZᵀ = 0) (HA : Matrix rA mA F2) (HB : Matrix rB mB F2) (e : mA → ι) (f : rA → ρZ)
    (ℓ : mB) (hres : ∀ j i, HZ (f j) (e i) = HA j i)
    (hout : ∀ k i, (∀ j, f j ≠ k) → HZ k (e i) = 0) :
    mergedHX HX HA HB e ℓ * (mergedHZ HZ HA HB f ℓ)ᵀ = 0 := by
  have hAB := hgpHX_mul_hgpHZ_transpose HB HA
  ext row col
  rcases row with a | p | i <;> rcases col with j | p' | k
  · have := congrFun (congrFun h a) (f j)
    simpa [Matrix.mul_apply, Fintype.sum_sum_type, mergedHX, mergedHZ] using this
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, mergedHX, mergedHZ]
  · have := congrFun (congrFun h a) k.val
    simpa [Matrix.mul_apply, Fintype.sum_sum_type, mergedHX, mergedHZ] using this
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, mergedHX, mergedHZ]
  · have := congrFun (congrFun hAB p) p'
    simpa [Matrix.mul_apply, Fintype.sum_sum_type, mergedHX, mergedHZ] using this
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, mergedHX, mergedHZ]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, mergedHX, mergedHZ, Function.swap,
      hres, CharTwo.add_self_eq_zero]
  · obtain ⟨b, t'⟩ := p'
    by_cases hb : b = ℓ
    · subst hb
      simp [Matrix.mul_apply, Fintype.sum_sum_type, mergedHX, mergedHZ, Function.swap,
        CharTwo.add_self_eq_zero]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, mergedHX, mergedHZ, Function.swap, hb]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, mergedHX, mergedHZ, Function.swap,
      hout k.val i k.property]

/-- The merged patch as a CSS code. -/
def mergedCode [DecidableEq ρZ] (HX : Matrix ρX ι F2) (HZ : Matrix ρZ ι F2)
    (h : HX * HZᵀ = 0)
    (HA : Matrix rA mA F2) (HB : Matrix rB mB F2) (e : mA → ι) (f : rA → ρZ) (ℓ : mB)
    (hres : ∀ j i, HZ (f j) (e i) = HA j i) (hout : ∀ k i, (∀ j, f j ≠ k) → HZ k (e i) = 0) :
    CSSCode (MergedQubit ι rA mA rB mB) :=
  CSSCode.ofCheck _ _ (mergedHX_mul_mergedHZ_transpose HX HZ h HA HB e f ℓ hres hout)

/-- **The joint logical operator is a stabilizer of the merged patch** (arXiv:2308.08648, SI,
Prop. `prop:merged-params`, second part): `X̄_A X̄_C`, with `X̄_A` the indicator of the range of
`e` and `X̄_C = e_ℓ ⊗ 𝟏` the column `ℓ` of the ancilla patch, is the product of the interface
checks `S^X_{T,i}`, because `𝟏 ∈ ker H_Ā`. -/
theorem jointX_mem_mergedCode [DecidableEq ρZ] (HX : Matrix ρX ι F2) (HZ : Matrix ρZ ι F2)
    (h : HX * HZᵀ = 0)
    (HA : Matrix rA mA F2) (HB : Matrix rB mB F2) (e : mA → ι) (f : rA → ρZ) (ℓ : mB)
    (hres : ∀ j i, HZ (f j) (e i) = HA j i) (hout : ∀ k i, (∀ j, f j ≠ k) → HZ k (e i) = 0)
    (hA1 : HA *ᵥ 1 = 0) {x : ι → F2}
    (hx : ∀ q, x q = ∑ i, if q = e i then 1 else 0) :
    (Sum.elim x (Sum.elim (xRep ℓ) 0) : MergedQubit ι rA mA rB mB → F2) ∈
      (mergedCode HX HZ h HA HB e f ℓ hres hout).C_X := by
  rw [mergedCode, CSSCode.ofCheck_C_X, LinearCode.mem_ofGenerator]
  refine ⟨Sum.elim 0 (Sum.elim 0 1), ?_⟩
  funext col
  rcases col with q | (⟨b, a⟩ | p) | t
  · simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, mergedHX, hx]
  · by_cases hb : b = ℓ
    · subst hb
      simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, mergedHX, xRep]
    · simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, mergedHX, xRep, hb]
  · simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, mergedHX, xRep]
  · have := congrFun hA1 t
    simpa [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, mergedHX, Matrix.mulVec] using this

omit [Fintype ι] [Fintype ρZ] [DecidableEq ι] in
/-- For the restriction `H_Ā = restrictToSupport HZ f x`, the checks outside the range of `f` do
not meet `supp x`, as required by `mergedHX_mul_mergedHZ_transpose`. -/
theorem restrictToSupport_hout {HZ : Matrix ρZ ι F2} {x : ι → F2} {r : Type*} {f : r → ρZ}
    (hf : ∀ i, (∃ j, x j ≠ 0 ∧ HZ i j ≠ 0) → ∃ k, f k = i) (k : ρZ) (i : {j // x j ≠ 0})
    (hk : ∀ j, f j ≠ k) : HZ k i.val = 0 := by
  by_contra hne
  obtain ⟨j, hj⟩ := hf k ⟨i.val, i.property, hne⟩
  exact hk j hj

/-- A binary vector is the sum of the unit vectors of its support. -/
theorem eq_sum_ite_val (x : ι → F2) (q : ι) :
    x q = ∑ i : {j // x j ≠ 0}, if q = i.val then 1 else 0 := by
  classical
  by_cases hq : x q = 0
  · rw [hq]
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    have : q ≠ i.val := fun h => i.property (h ▸ hq)
    simp [this]
  · rw [Finset.sum_eq_single ⟨q, hq⟩]
    · simp [f2_ne_zero hq]
    · intro i _ hi
      have : q ≠ i.val := fun h => hi (Subtype.ext h.symm)
      simp [this]
    · simp

/-- **`X̄_C X̄_A ∈ ⟨S_M⟩` for the ancilla patch of a minimum-weight logical** (arXiv:2308.08648,
SI, Prop. `prop:merged-params`): the instance of `jointX_mem_mergedCode` with
`H_Ā = restrictToSupport HZ f x` and `e` the inclusion of `supp x`. Here `x` is a
minimum-weight `X`-logical of `A` and `f` selects every check meeting `supp x`. -/
theorem jointX_mem_mergedCode_restrict [DecidableEq ρZ] (HX : Matrix ρX ι F2)
    (HZ : Matrix ρZ ι F2) (h : HX * HZᵀ = 0) {x : ι → F2}
    (hx : x ∈ (CSSCode.ofCheck HX HZ h).C_Z.dual) (hxX : x ∉ (CSSCode.ofCheck HX HZ h).C_X)
    (hmin : ∀ y ∈ (CSSCode.ofCheck HX HZ h).C_Z.dual, y ∉ (CSSCode.ofCheck HX HZ h).C_X →
      hammingNorm x ≤ hammingNorm y)
    (f : rA → ρZ) (hf : ∀ i, (∃ j, x j ≠ 0 ∧ HZ i j ≠ 0) → ∃ k, f k = i)
    (HB : Matrix rB mB F2) (ℓ : mB) :
    (Sum.elim x (Sum.elim (xRep ℓ) 0) :
        MergedQubit ι rA {j // x j ≠ 0} rB mB → F2) ∈
      (mergedCode HX HZ h (restrictToSupport HZ f x) HB Subtype.val f ℓ (fun _ _ => rfl)
        (restrictToSupport_hout hf)).C_X :=
  jointX_mem_mergedCode HX HZ h _ HB _ f ℓ _ _
    ((mem_ker_restrictToSupport_iff HX HZ h hx hxX hmin f hf 1).2 (Or.inr rfl))
    (eq_sum_ite_val x)

end Merged

end HGPSurgery
