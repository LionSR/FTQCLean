/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ProductCodes.HGP.LogicalBasis

/-!
# Logical action of the horizontal Pauli product measurement gadget for hypergraph products

Xu et al., arXiv:2407.18490, §III.D.2 (Alg. *Horizontal PPMs for HGP code* and the Theorem
`theorem:horizontal_PPMs_FT`).

Let `Q = CSSCode.hgp A B` with information sets `IA` of `ker A` and `IB` of `ker B`, carrying the
canonical logical basis `X̄_{a,b}`, `Z̄_{a,b}` of `HGPLogicalBasis`. (In the library convention the
first factor `A` is the source's horizontal code `H₂`.) Fix disjoint hyperedges
`E t ⊆ IA` with chosen roots `root t ∈ E t` (`HorizontalHyperedges`). The gadget

* punctures `A` on the information bits `S = IA ∖ ⋃ₜ E t` outside the hyperedges and augments it
  with the repetition checks `e_a + e_{root t}` (`a ∈ E t`, `a ≠ root t`), giving the ancilla
  check matrix `A' = A^{S,+H_rep}` (`HorizontalHyperedges.ancillaCheck`) and the ancilla code
  `Q' = CSSCode.hgp A' B`;
* applies the homomorphic CNOT of the puncture–augment chain map `γ` from `Q` to `Q'`
  (`HorizontalHyperedges.ppmMap`), which preserves the joint stabilizer
  (`HorizontalHyperedges.mapAut_homCNOT_ppmMap`).

Main statements, for every `t` and `b ∈ IB`:

* The ancilla has logical operators `X̄'_{t,b} = e_{root t} ⊗ b^B_b` and
  `Z̄'_{t,b} = (∑_{a ∈ E t} b^A_a)|_{nA ∖ S} ⊗ e_b` with `X̄'_{t,b} ⬝ᵥ Z̄'_{t',b'} = δ δ`
  (`ancillaX_mem`, `ancillaZ_mem`, `ancillaX_dotProduct_ancillaZ`).
* `Z̄'_{t,b} ↦ (∏_{a ∈ E t} Z̄_{a,b}) ⊗ Z̄'_{t,b}` exactly (`homCNOT_ancillaZ`, eq.
  (logical_action_Z)).
* `X̄_{a,b} ↦ X̄_{a,b} ⊗ X̄'_{t,b}` up to an `X`-stabilizer of the ancilla for `a ∈ E t`
  (`homCNOT_canonicalX_of_mem`, eq. (logical_action_X)), and `X̄_{a,b}` is unchanged for
  `a ∈ S` (`homCNOT_canonicalX_of_mem_punct`).
* The ancilla's classical factor has distance at least that of `A`
  (`minDist_le_minDist_ancillaCheck`).

The Steane-type readout (measure `Q'` transversally in the `Z` basis) then measures the products
`∏_{a ∈ E t} Z̄_{a,b}`; that last step is the generic measurement-by-CNOT argument and is not
restated here. The completeness of the ancilla's logical basis and the fault-tolerance part of the
theorem are not formalized.
-/

open Matrix
open scoped Kronecker

variable {rA nA rB nB τ : Type*} [Fintype rA] [Fintype nA] [Fintype rB] [Fintype nB] [Fintype τ]
  [DecidableEq rA] [DecidableEq nA] [DecidableEq rB] [DecidableEq nB] [DecidableEq τ]

/-! ### A generic row-space lemma for hypergraph products -/

/-- `w ⊗ v` on the `nA × nB` block, for `w` in the row space of `A` and `v ∈ ker B`, is an
`X`-stabilizer of `CSSCode.hgp A B`. -/
theorem hgp_rowSpace_tensor_mem_C_X (A : Matrix rA nA F2) (B : Matrix rB nB F2) (y : rA → F2)
    {v : nB → F2} (hv : B *ᵥ v = 0) :
    (Sum.elim (fun p : nA × nB => (y ᵥ* A) p.1 * v p.2) 0 : (nA × nB) ⊕ (rA × rB) → F2) ∈
      (CSSCode.hgp A B).C_X := by
  rw [CSSCode.hgp, CSSCode.ofCheck_C_X, LinearCode.mem_ofGenerator]
  refine ⟨fun q => y q.1 * v q.2, ?_⟩
  funext p
  rcases p with ⟨i, j⟩ | ⟨r, c⟩
  · simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, hgpHX_apply_inl, Sum.elim_inl]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r' _ => ?_
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte]; ring
    · intro j' _ hj'; simp [hj']
    · intro h; exact absurd (Finset.mem_univ j) h
  · have hc := congrFun hv c
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hc
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, hgpHX_apply_inr, Sum.elim_inr,
      Pi.zero_apply]
    rw [Finset.sum_eq_single r]
    · simp only [↓reduceIte]
      simp_rw [mul_assoc, ← Finset.mul_sum, mul_comm (v _) (B c _), hc, mul_zero]
    · intro r' _ hr'
      exact Finset.sum_eq_zero fun _ _ => by simp [hr']
    · intro h; exact absurd (Finset.mem_univ r) h

/-! ### Kronecker products with the identity -/

omit [Fintype nA] [DecidableEq nA] in
private theorem kronecker_one_mulVec_apply {k : Type*} [Fintype k] (M : Matrix nA k F2)
    (f : k × nB → F2) (i : nA) (j : nB) :
    ((M ⊗ₖ (1 : Matrix nB nB F2)) *ᵥ f) (i, j) = (M *ᵥ fun i' => f (i', j)) i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

omit [DecidableEq nA] in
theorem vecMul_kronecker_one_apply {k : Type*} (M : Matrix nA k F2) (f : nA × nB → F2) (i : k)
    (j : nB) : (f ᵥ* (M ⊗ₖ (1 : Matrix nB nB F2))) (i, j) = ((fun i' => f (i', j)) ᵥ* M) i := by
  simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-! ### Hyperedges and the ancilla code -/

/-- A family of disjoint **horizontal hyperedges** inside the information set `IA`, each with a
chosen root (arXiv:2407.18490, §III.D.2: `𝓔_h = {e_i}` disjoint; the root is the first element
`∑_{k<i} |e_k| + 1` of `e_i` in the source's ordering). -/
structure HorizontalHyperedges (IA : Finset nA) (τ : Type*) where
  /-- The hyperedges. -/
  E : τ → Finset nA
  /-- The root of each hyperedge. -/
  root : τ → nA
  subset : ∀ t, E t ⊆ IA
  root_mem : ∀ t, root t ∈ E t
  disjoint : ∀ t t', t ≠ t' → Disjoint (E t) (E t')

namespace HorizontalHyperedges

variable {IA : Finset nA} (𝓔 : HorizontalHyperedges IA τ)

/-- The punctured bits `S = IA ∖ ⋃ₜ E t` (Alg. *Horizontal PPMs*, line 1). -/
def punct : Finset nA :=
  IA.filter fun a => ∀ t, a ∉ 𝓔.E t

/-- Row index of the repetition checks: pairs `(t, a)` with `a ∈ E t`, `a ≠ root t`. -/
abbrev RepIndex : Type _ :=
  {p : τ × nA // p.2 ∈ 𝓔.E p.1 ∧ p.2 ≠ 𝓔.root p.1}

omit [Fintype nA] [DecidableEq τ] in
theorem mem_punct {a : nA} : a ∈ 𝓔.punct ↔ a ∈ IA ∧ ∀ t, a ∉ 𝓔.E t := by
  simp [punct]

omit [Fintype nA] [DecidableEq τ] in
theorem notMem_punct_of_mem {t : τ} {a : nA} (ha : a ∈ 𝓔.E t) : a ∉ 𝓔.punct :=
  fun h => (𝓔.mem_punct.1 h).2 t ha

/-- The repetition checks `H_rep^{𝓔}` on the remaining bits: row `(t, a)` is `e_a + e_{root t}`
(arXiv:2407.18490, §III.D.2). -/
def repCheck : Matrix 𝓔.RepIndex {j // j ∉ 𝓔.punct} F2 :=
  fun p j => if j.val = p.val.2 ∨ j.val = 𝓔.root p.val.1 then 1 else 0

/-- The ancilla check matrix `A' = A^{S,+H_rep}`: `A` punctured on `S` and augmented by the
repetition checks (Alg. *Horizontal PPMs*, line 2). -/
def ancillaCheck (A : Matrix rA nA F2) : Matrix (rA ⊕ 𝓔.RepIndex) {j // j ∉ 𝓔.punct} F2 :=
  punctureAugment A 𝓔.punct 𝓔.repCheck

/-- The qubit map of the homomorphic CNOT from `hgp A B` to the ancilla `hgp A' B`, which
identifies qubits with the same coordinates (proof of Theorem `horizontal_PPMs_FT`). -/
def ppmMap : Matrix ((nA × nB) ⊕ (rA × rB))
    (({j // j ∉ 𝓔.punct} × nB) ⊕ ((rA ⊕ 𝓔.RepIndex) × rB)) F2 :=
  hgpQubitMap (punctureIncl 𝓔.punct) (punctureProj rA 𝓔.RepIndex) 1 1

/-- **The horizontal-PPM homomorphic CNOT preserves the joint stabilizer** (arXiv:2407.18490,
Props. *Classically induced homomorphism for homological product codes* and
*Puncturing–Augmenting homomorphism*). -/
theorem mapAut_homCNOT_ppmMap (A : Matrix rA nA F2) (B : Matrix rB nB F2) :
    ((CSSCode.hgp A B).directSum (CSSCode.hgp (𝓔.ancillaCheck A) B)).toStabCode.mapAut
        (PauliAut.homCNOT 𝓔.ppmMap) =
      ((CSSCode.hgp A B).directSum (CSSCode.hgp (𝓔.ancillaCheck A) B)).toStabCode :=
  mapAut_homCNOT_hgp_punctureAugment A B 𝓔.punct 𝓔.repCheck

omit [Fintype rA] [DecidableEq rA] [DecidableEq τ] in
/-- The classical factor of the ancilla has distance at least that of `A` (proof of Theorem
`horizontal_PPMs_FT`, "the distance of `H₂'` is preserved"). -/
theorem minDist_le_minDist_ancillaCheck (A : Matrix rA nA F2) :
    ClassicalCode.minDist (LinearCode.ofCheck A : Set (nA → F2)) ≤
      ClassicalCode.minDist (LinearCode.ofCheck (𝓔.ancillaCheck A) :
        Set ({j // j ∉ 𝓔.punct} → F2)) :=
  minDist_le_minDist_punctureAugment A 𝓔.punct 𝓔.repCheck

/-! ### Logical operators of the ancilla -/

variable {A : Matrix rA nA F2} (hA : (LinearCode.ofCheck A).IsInfoSet IA)

/-- The merged codeword `∑_{a ∈ E t} b^A_a ∈ ker A` (eq. (generator_mat_new_code)). -/
noncomputable def merged (t : τ) : nA → F2 :=
  ∑ a : IA, if a.val ∈ 𝓔.E t then LinearCode.infoVec hA a else 0

omit [Fintype rA] [Fintype τ] [DecidableEq rA] [DecidableEq τ] in
theorem merged_mem (t : τ) : 𝓔.merged hA t ∈ LinearCode.ofCheck A := by
  refine Submodule.sum_mem _ fun a _ => ?_
  split_ifs
  · exact LinearCode.infoVec_mem hA a
  · exact Submodule.zero_mem _

omit [Fintype rA] [Fintype τ] [DecidableEq rA] [DecidableEq τ] in
theorem merged_apply_of_mem (t : τ) {i : nA} (hi : i ∈ IA) :
    𝓔.merged hA t i = if i ∈ 𝓔.E t then 1 else 0 := by
  simp only [merged, Finset.sum_apply]
  rw [Finset.sum_eq_single ⟨i, hi⟩]
  · have := LinearCode.infoVec_apply hA ⟨i, hi⟩ ⟨i, hi⟩
    split_ifs with h <;> simp_all
  · intro a _ ha
    have := LinearCode.infoVec_apply hA a ⟨i, hi⟩
    split_ifs with h
    · rw [this, ite_eq_right_of_eq_false _ _ (eq_false fun h' => ha h'.symm)]
    · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

omit [Fintype rA] [DecidableEq rA] [DecidableEq τ] in
theorem merged_eq_zero_of_mem_punct (t : τ) {i : nA} (hi : i ∈ 𝓔.punct) :
    𝓔.merged hA t i = 0 := by
  obtain ⟨hiI, hE⟩ := 𝓔.mem_punct.1 hi
  rw [𝓔.merged_apply_of_mem hA t hiI, ite_eq_right_of_eq_false _ _ (eq_false (hE t))]

omit [Fintype rA] [DecidableEq rA] [DecidableEq τ] in
/-- Extending the restricted merged codeword by zero recovers it. -/
theorem punctureIncl_mulVec_merged (t : τ) :
    punctureIncl 𝓔.punct *ᵥ (fun j : {j // j ∉ 𝓔.punct} => 𝓔.merged hA t j.val) =
      𝓔.merged hA t := by
  funext i
  rw [punctureIncl_mulVec]
  split_ifs with h
  · exact (𝓔.merged_eq_zero_of_mem_punct hA t h).symm
  · rfl

omit [Fintype rA] [Fintype τ] [DecidableEq rA] [DecidableEq τ] in
/-- On two members of one hyperedge `E t'`, the merged codeword of `E t` takes the same value. -/
theorem merged_apply_eq (t : τ) {t' : τ} {a a' : nA} (ha : a ∈ 𝓔.E t') (ha' : a' ∈ 𝓔.E t') :
    𝓔.merged hA t a = 𝓔.merged hA t a' := by
  classical
  rw [𝓔.merged_apply_of_mem hA t (𝓔.subset t' ha), 𝓔.merged_apply_of_mem hA t (𝓔.subset t' ha')]
  by_cases htt : t' = t
  · subst htt; simp [ha, ha']
  · have hd := 𝓔.disjoint t' t htt
    rw [ite_eq_right_of_eq_false _ _ (eq_false (Finset.disjoint_left.1 hd ha)),
      ite_eq_right_of_eq_false _ _ (eq_false (Finset.disjoint_left.1 hd ha'))]

omit [Fintype rA] [DecidableEq rA] [DecidableEq τ] in
/-- The restricted merged codeword lies in the kernel of the ancilla check matrix
(arXiv:2407.18490, proof of Theorem `horizontal_PPMs_FT`:
`ker H₂' = span {(∑_{j ∈ e_i} b_j)|_{[n₂] ∖ S}}`). -/
theorem restrictedMerged_mem (t : τ) :
    (fun j : {j // j ∉ 𝓔.punct} => 𝓔.merged hA t j.val) ∈
      LinearCode.ofCheck (𝓔.ancillaCheck A) := by
  rw [LinearCode.mem_ofCheck]
  funext p
  rcases p with i | p
  · have h := congrFun (LinearCode.mem_ofCheck.1 (𝓔.merged_mem hA t)) i
    rw [← 𝓔.punctureIncl_mulVec_merged hA t, Matrix.mulVec_mulVec, mul_punctureIncl] at h
    simpa [ancillaCheck, punctureAugment, Matrix.mulVec, Matrix.fromRows_apply_inl] using h
  · obtain ⟨⟨t', a⟩, ha, hne⟩ := p
    have hroot := 𝓔.root_mem t'
    simp only [ancillaCheck, punctureAugment, Matrix.mulVec, Matrix.fromRows_apply_inr,
      Pi.zero_apply, repCheck, dotProduct, ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    have hfilt : (Finset.univ.filter fun j : {j // j ∉ 𝓔.punct} => j.val = a ∨ j.val = 𝓔.root t') =
        {⟨a, 𝓔.notMem_punct_of_mem ha⟩, ⟨𝓔.root t', 𝓔.notMem_punct_of_mem hroot⟩} := by
      ext j; simp [Subtype.ext_iff]
    rw [hfilt, Finset.sum_pair (fun h => hne (congrArg Subtype.val h)),
      𝓔.merged_apply_eq hA t ha hroot]
    exact CharTwo.add_self_eq_zero _

variable (B : Matrix rB nB F2) {IB : Finset nB} (hB : (LinearCode.ofCheck B).IsInfoSet IB)

/-- The ancilla `Z`-logical `Z̄'_{t,b} = (∑_{a ∈ E t} b^A_a)|_{nA ∖ S} ⊗ e_b`. -/
noncomputable def ancillaZ (t : τ) (b : IB) :
    ({j // j ∉ 𝓔.punct} × nB) ⊕ ((rA ⊕ 𝓔.RepIndex) × rB) → F2 :=
  hgpLogicalZ (rA ⊕ 𝓔.RepIndex) rB (fun j : {j // j ∉ 𝓔.punct} => 𝓔.merged hA t j.val) b.val

/-- The ancilla `X`-logical `X̄'_{t,b} = e_{root t} ⊗ b^B_b`. -/
noncomputable def ancillaX (t : τ) (b : IB) :
    ({j // j ∉ 𝓔.punct} × nB) ⊕ ((rA ⊕ 𝓔.RepIndex) × rB) → F2 :=
  hgpLogicalX (rA ⊕ 𝓔.RepIndex) rB ⟨𝓔.root t, 𝓔.notMem_punct_of_mem (𝓔.root_mem t)⟩
    (LinearCode.infoVec hB b)

theorem ancillaZ_mem (t : τ) (b : IB) :
    𝓔.ancillaZ hA t b ∈ (CSSCode.hgp (𝓔.ancillaCheck A) B).C_X.dual :=
  hgpLogicalZ_mem_dual_C_X _ B (𝓔.restrictedMerged_mem hA t) _

theorem ancillaX_mem (t : τ) (b : IB) :
    𝓔.ancillaX B hB t b ∈ (CSSCode.hgp (𝓔.ancillaCheck A) B).C_Z.dual :=
  hgpLogicalX_mem_dual_C_Z _ B _ (LinearCode.infoVec_mem hB b)

omit [DecidableEq rA] [DecidableEq rB] in
/-- **Canonical pairing of the ancilla logicals**: `X̄'_{t,b} ⬝ᵥ Z̄'_{t',b'} = δ_{tt'} δ_{bb'}`. -/
theorem ancillaX_dotProduct_ancillaZ (t t' : τ) (b b' : IB) :
    𝓔.ancillaX B hB t b ⬝ᵥ 𝓔.ancillaZ hA t' b' = if (t, b) = (t', b') then 1 else 0 := by
  rw [ancillaX, ancillaZ, hgpLogicalX_dotProduct_hgpLogicalZ,
    𝓔.merged_apply_of_mem hA t' (𝓔.subset t (𝓔.root_mem t)),
    LinearCode.infoVec_apply hB b b']
  by_cases htt : t = t'
  · subst htt
    by_cases hbb : b' = b
    · subst hbb; simp [𝓔.root_mem t]
    · simp [hbb, Ne.symm hbb]
  · have hnot : 𝓔.root t ∉ 𝓔.E t' :=
      Finset.disjoint_left.1 (𝓔.disjoint t t' htt) (𝓔.root_mem t)
    simp [hnot, htt]

/-! ### The logical action -/

omit [DecidableEq τ] in
/-- `γ` maps the ancilla `Z`-logical `Z̄'_{t,b}` to `∑_{a ∈ E t} Z̄_{a,b}`. -/
theorem ppmMap_mulVec_ancillaZ (t : τ) (b : IB) :
    𝓔.ppmMap *ᵥ 𝓔.ancillaZ hA t b = hgpLogicalZ rA rB (𝓔.merged hA t) b.val := by
  funext p
  rcases p with ⟨i, j⟩ | ⟨r, c⟩
  · rw [ppmMap, hgpQubitMap, Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_inl, Matrix.zero_mulVec, add_zero]
    rw [_root_.kronecker_one_mulVec_apply]
    simp only [ancillaZ, hgpLogicalZ, Sum.elim_inl, Function.comp_apply]
    by_cases hj : j = b.val
    · subst hj
      simp only [↓reduceIte]
      exact congrFun (𝓔.punctureIncl_mulVec_merged hA t) i
    · simp only [hj, ↓reduceIte]
      exact congrFun (Matrix.mulVec_zero _) i
  · rw [ppmMap, hgpQubitMap, Matrix.fromBlocks_mulVec]
    simp [ancillaZ, hgpLogicalZ]

omit [Fintype rA] [Fintype rB] [Fintype τ] [DecidableEq rA] [DecidableEq rB]
  [DecidableEq τ] in
/-- `∑_{a ∈ E t} Z̄_{a,b}` is the product vector `(∑_{a ∈ E t} b^A_a) ⊗ e_b`. -/
theorem sum_canonicalZ (t : τ) (b : IB) :
    ∑ a : IA, (if a.val ∈ 𝓔.E t then hgpCanonicalZ hA hB (a, b) else 0) =
      hgpLogicalZ rA rB (𝓔.merged hA t) b.val := by
  funext p
  rcases p with ⟨i, j⟩ | ⟨r, c⟩
  · simp only [Finset.sum_apply, hgpCanonicalZ, hgpLogicalZ, Sum.elim_inl, merged]
    split_ifs with hj
    · refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs <;> simp [hj]
    · refine Finset.sum_eq_zero fun a _ => ?_
      split_ifs <;> simp [hj]
  · simp only [Finset.sum_apply, hgpCanonicalZ, hgpLogicalZ, Sum.elim_inr, Pi.zero_apply]
    exact Finset.sum_eq_zero fun a _ => by split_ifs <;> rfl

omit [DecidableEq τ] in
/-- **Logical action on the ancilla `Z`-logicals** (arXiv:2407.18490, eq. (logical_action_Z)):
the homomorphic CNOT maps `Z̄'_{t,b}` to `(∏_{a ∈ E t} Z̄_{a,b}) ⊗ Z̄'_{t,b}`. -/
theorem homCNOT_ancillaZ (t : τ) (b : IB) :
    PauliAut.homCNOT 𝓔.ppmMap (Pauli.ofZ (Sum.elim 0 (𝓔.ancillaZ hA t b))) =
      Pauli.ofZ (Sum.elim
        (∑ a : IA, if a.val ∈ 𝓔.E t then hgpCanonicalZ hA hB (a, b) else 0)
        (𝓔.ancillaZ hA t b)) := by
  rw [CSSCode.homCNOT_ofZ_inr, 𝓔.ppmMap_mulVec_ancillaZ, ← 𝓔.sum_canonicalZ hA B hB]

omit [DecidableEq τ] in
/-- `X̄_{a,b} γ` is `X̄_{a,b}` restricted to the remaining coordinates. -/
theorem hgpLogicalX_vecMul_ppmMap (a : nA) (v : nB → F2) :
    hgpLogicalX rA rB a v ᵥ* 𝓔.ppmMap =
      if h : a ∈ 𝓔.punct then 0 else hgpLogicalX (rA ⊕ 𝓔.RepIndex) rB ⟨a, h⟩ v := by
  funext p
  rcases p with ⟨i, j⟩ | ⟨r, c⟩
  · rw [ppmMap, hgpQubitMap, Matrix.vecMul_fromBlocks]
    simp only [Sum.elim_inl, Pi.add_apply]
    rw [vecMul_kronecker_one_apply, vecMul_punctureIncl]
    by_cases h2 : a ∈ 𝓔.punct
    · have : i.val ≠ a := fun h => i.property (h ▸ h2)
      simp [hgpLogicalX, h2, this]
    · simp [hgpLogicalX, h2, Subtype.ext_iff]
  · rw [ppmMap, hgpQubitMap, Matrix.vecMul_fromBlocks]
    simp only [Sum.elim_inr, hgpLogicalX]
    split_ifs <;> simp

omit [DecidableEq τ] in
/-- **Logical `X̄_{a,b}` outside the hyperedges is unchanged** (arXiv:2407.18490, proof of
Theorem `horizontal_PPMs_FT`, "other logical operators … remain unchanged"). -/
theorem homCNOT_canonicalX_of_mem_punct (a : nA) (ha : a ∈ 𝓔.punct) (v : nB → F2) :
    PauliAut.homCNOT 𝓔.ppmMap (Pauli.ofX (Sum.elim (hgpLogicalX rA rB a v) 0)) =
      Pauli.ofX (Sum.elim (hgpLogicalX rA rB a v) 0) := by
  rw [CSSCode.homCNOT_ofX_inl, 𝓔.hgpLogicalX_vecMul_ppmMap, dite_eq_left_of_eq_true (eq_true ha)]

/-- **Logical action on `X̄_{a,b}` for `a` in a hyperedge** (arXiv:2407.18490,
eq. (logical_action_X)): for `a ∈ E t`, the homomorphic CNOT maps `X̄_{a,b}` to
`X̄_{a,b} ⊗ X̄'_{t,b}` up to an `X`-stabilizer of the ancilla. -/
theorem homCNOT_canonicalX_of_mem (t : τ) {a : IA} (ha : a.val ∈ 𝓔.E t) (b : IB) :
    ∃ s ∈ (CSSCode.hgp (𝓔.ancillaCheck A) B).C_X,
      PauliAut.homCNOT 𝓔.ppmMap (Pauli.ofX (Sum.elim (hgpCanonicalX hA hB (a, b)) 0)) =
        Pauli.ofX (Sum.elim (hgpCanonicalX hA hB (a, b)) (𝓔.ancillaX B hB t b + s)) := by
  rw [CSSCode.homCNOT_ofX_inl, hgpCanonicalX, 𝓔.hgpLogicalX_vecMul_ppmMap,
    dite_eq_right_of_eq_false (eq_false (𝓔.notMem_punct_of_mem ha))]
  set v := LinearCode.infoVec hB b
  have hv : B *ᵥ v = 0 := LinearCode.mem_ofCheck.1 (LinearCode.infoVec_mem hB b)
  by_cases hroot : a.val = 𝓔.root t
  · refine ⟨0, Submodule.zero_mem _, ?_⟩
    rw [add_zero, ancillaX]
    congr 3
    exact Subtype.ext hroot
  · set p : 𝓔.RepIndex := ⟨(t, a.val), ha, hroot⟩
    refine ⟨Sum.elim (fun q => ((Pi.single (Sum.inr p) 1 : rA ⊕ 𝓔.RepIndex → F2) ᵥ*
      𝓔.ancillaCheck A) q.1 * v q.2) 0,
      hgp_rowSpace_tensor_mem_C_X _ B _ hv, ?_⟩
    congr 2
    funext q
    rcases q with ⟨j, k⟩ | ⟨r, c⟩
    · simp only [ancillaX, hgpLogicalX, Pi.add_apply, Sum.elim_inl, Matrix.single_one_vecMul,
        Matrix.row_apply, ancillaCheck, punctureAugment, Matrix.fromRows_apply_inr, repCheck, p]
      by_cases h1 : j.val = a.val
      · have h2 : j.val ≠ 𝓔.root t := h1 ▸ hroot
        simp [Subtype.ext_iff, h1, hroot]
      · by_cases h2 : j.val = 𝓔.root t
        · simp [Subtype.ext_iff, h2, Ne.symm hroot, v, CharTwo.add_self_eq_zero]
        · simp [Subtype.ext_iff, h1, h2]
    · simp [ancillaX, hgpLogicalX]

end HorizontalHyperedges
