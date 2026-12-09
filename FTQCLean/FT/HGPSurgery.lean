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
`docs/paper-gaps/xu_hgp_homomorphic_gadgets.tex`.

The matching lower bound `m_B` on the `Z`-distance (the source's disjoint-representatives
argument), the merged patch (Def. *Merged Patch*, Prop. `prop:merged-params`) and the dressed
distance of the surgery subsystem code (Thm. `prop:subsystem-distance`) are not formalized here.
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
    refine ⟨j.1, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [j.2] using (Finset.mem_filter.1 hj).2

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
        ∑ j : {j // x j ≠ 0}, HZ i j.1 * w j := by
    intro w i
    simp only [Matrix.mulVec, dotProduct, mul_dite, mul_zero]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun j => x j ≠ 0)]
    rw [Finset.sum_eq_zero (s := Finset.univ)
      (fun (j : {j // ¬ x j ≠ 0}) _ => by simp [show ¬ x j.1 ≠ 0 from j.2]), add_zero]
    exact Finset.sum_congr rfl fun j _ => by simp [j.2]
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
        exact Finset.sum_eq_zero fun j _ => by rw [hi j.1 j.2, zero_mul]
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

end HGPSurgery
