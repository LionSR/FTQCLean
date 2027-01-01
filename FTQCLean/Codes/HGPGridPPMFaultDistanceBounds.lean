/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.HGPGridPPMFaultDistance
import FTQCLean.Stabilizer.Expander.SmallSetFlip

/-!
# The fault distance of the horizontal and grid Pauli product measurements is at least `d`

Xu et al. (arXiv:2407.18490, proof of Theorem `theorem:horizontal_PPMs_FT`) conclude that the
horizontal Pauli product measurement of `hgp A B` is fault-tolerant because the ancilla code
`hgp A' B`, with `A' = A^{S,+H_rep}`, has distance at least `d`. In the fault model of
arXiv:2610.10731, Prop. `prop:fd` (formalized in
`FTQCLean.Codes.HomomorphicMeasurementFaultDistance`) this file proves the claim: the least
weight of an undetected harmful set of faults is at least
the Tillich–Zémor bound `min(d(ker A), d(ker B), d(ker Aᵀ), d(ker Bᵀ))` of the data code, which is
`d = min(d_A, d_B)` for full-rank `A` and `B`, the source's setting.

**The two ingredients.**

* The homomorphic CNOT identifies qubits with equal coordinates, so it copies an error without
  increasing its weight in either direction: every row and every column of `ppmMap` has at most
  one nonzero entry (`HorizontalHyperedges.hammingNorm_ppmMap_mulVec_le`,
  `HorizontalHyperedges.hammingNorm_ppmMap_transpose_mulVec_le`).
* The augmented check matrix `A'` has no new low-weight row dependencies: for an information set
  `I_A ⊇ S ∪ ⋃ₜ E t`, every vector of `ker A'ᵀ` vanishes on the repetition checks and restricts
  to a vector of `ker Aᵀ` (`HorizontalHyperedges.minDist_transpose_le_ancillaCheck`). The source
  states this as "`H₂'` is still full-rank".

**Bounds.** With these, `d_X ≥ d_X(hgp A' B) ≥ min(d(ker B), d(ker Aᵀ))`
(`HomMeasFault.le_dX`), the `X`-type fault distance `min(d, d_X)` is at least
`min(d(ker B), d(ker Aᵀ))`, and the `Z`-type fault distance is at least the `Z`-distance of the
data code, `min(d(ker A), d(ker Bᵀ))`, for every space `T` of trivially acting `Z`-operators that
contains the `Z`-stabilizers (`HomMeasFault.le_zFaultDist`). The combined fault distance is the
minimum of the two (`HomMeasFault.faultDist_eq_min_of_split`).

No correction of the source's claim is needed. **Scope restriction (one read-out logical, the
fault model of Prop. `prop:fd`):** the bound is for the single-round fault model of
`HomMeasFault` and one read-out ancilla logical; the `d` rounds of ancilla preparation, the mask
step of the grid gadget and the outcome bookkeeping are not modelled. Recorded in
`docs/paper-gaps/xu24_hgp_homomorphic_gadgets.tex`.

Source: Q. Xu et al., arXiv:2407.18490, §III.D.2 (Theorem `theorem:horizontal_PPMs_FT`) and
§IV.A (Alg. `alg:HGP_grid_PPMs`); arXiv:2610.10731, SI, Prop. `prop:fd`.
-/

open Matrix Finset

/-! ### Generic lower bounds -/

namespace HomMeasFault

variable {n N rZ rZ' : Type*} [Fintype n] [Fintype N]

/-- **A lower bound for `d_X`** (arXiv:2610.10731, eq. `eq:dX`). If the CNOT pattern does not
increase weights, `|F e| ≤ |e|`, and every `v` with `H'_Z v = 0` and `z' · v = 1` has weight at
least `D`, then `D ≤ d_X`: the vector `F e_d + e_a` of an admissible pair has weight at most
`|e_d| + |e_a| ≤ 2 |e_d| + |e_a|`. -/
theorem le_dX (HZ' : Matrix rZ' N F2) (F : Matrix N n F2) (z' : N → F2) {D : ℕ∞}
    (hF : ∀ e, hammingNorm (F *ᵥ e) ≤ hammingNorm e)
    (hD : ∀ v, HZ' *ᵥ v = 0 → z' ⬝ᵥ v = 1 → D ≤ hammingNorm v) : D ≤ dX HZ' F z' := by
  refine le_iInf₂ fun p hp ↦ (hD _ hp.1 hp.2).trans ?_
  have h1 := hammingNorm_add_le (F *ᵥ p.1) p.2
  have h2 := hF p.1
  exact Nat.cast_le.2 (by omega)

/-- **A lower bound for the data distance** of arXiv:2610.10731, Prop. `prop:fd`. -/
theorem le_dataDist (HZ : Matrix rZ n F2) (SX : Submodule F2 (n → F2)) {D : ℕ∞}
    (hD : ∀ x, HZ *ᵥ x = 0 → x ∉ SX → D ≤ hammingNorm x) : D ≤ dataDist HZ SX :=
  le_iInf₂ fun x hx ↦ hD x hx.1 hx.2

/-- **A lower bound for the `Z`-type fault distance** (arXiv:2610.10731, eq. `eq:dZ`). If the
back-propagation of `Z` errors does not increase weights, `|Fᵀ δ| ≤ |δ|`, and every vector of
`ker H_X` outside `T` has weight at least `D`, then `D ≤ d_Z`: the data error `Fᵀ δ_b + e` of an
undetected harmful set has weight at most `|δ_b| + |e|`. -/
theorem le_zFaultDist {rX rX' : Type*} (HX : Matrix rX n F2) (HX' : Matrix rX' N F2)
    (F : Matrix N n F2) (T : Submodule F2 (n → F2)) {D : ℕ∞}
    (hF : ∀ δ, hammingNorm (Fᵀ *ᵥ δ) ≤ hammingNorm δ)
    (hD : ∀ v, HX *ᵥ v = 0 → v ∉ T → D ≤ hammingNorm v) : D ≤ zFaultDist HX HX' F T := by
  refine le_iInf₂ fun c hc ↦ (hD _ hc.1.2 hc.2).trans ?_
  have h1 := hammingNorm_add_le (Fᵀ *ᵥ c.1) c.2.2
  have h2 := hF c.1
  exact Nat.cast_le.2 (by omega)

end HomMeasFault

/-! ### The ancilla check matrix has no new row dependencies -/

variable {rA nA rB nB τ : Type*} [Fintype rA] [Fintype nA] [Fintype rB] [Fintype nB] [Fintype τ]
  [DecidableEq rA] [DecidableEq nA] [DecidableEq rB] [DecidableEq nB] [DecidableEq τ]

namespace HorizontalHyperedges

variable {IA : Finset nA} (𝓔 : HorizontalHyperedges IA τ)

omit [Fintype nA] [DecidableEq τ] in
/-- A repetition check has a unique check on each of its non-root bits (arXiv:2407.18490,
§III.D.2: the rows of `H_rep` are `e_a + e_{root}`, on disjoint hyperedges). -/
theorem repCheck_eq_zero_of_ne (p p' : 𝓔.RepIndex) (hp : p' ≠ p) :
    𝓔.repCheck p' ⟨p.val.2, 𝓔.notMem_punct_of_mem p.property.1⟩ = 0 := by
  simp only [repCheck, ite_eq_right_iff]
  rintro (h | h)
  · -- the bit of `p` is the bit of `p'`: same hyperedge by disjointness
    have ht : p'.val.1 = p.val.1 := by
      by_contra hne
      exact disjoint_left.1 (𝓔.disjoint _ _ hne) p'.property.1 (h ▸ p.property.1)
    exact absurd (Subtype.ext (Prod.ext ht h.symm)) hp
  · -- the bit of `p` is the root of the hyperedge of `p'`, hence of its own hyperedge
    have ht : p'.val.1 = p.val.1 := by
      by_contra hne
      exact disjoint_left.1 (𝓔.disjoint _ _ hne) (𝓔.root_mem p'.val.1) (h ▸ p.property.1)
    exact (p.property.2 (h.trans (congrArg 𝓔.root ht))).elim

omit [Fintype nA] [DecidableEq τ] in
/-- A repetition check takes the value one on its own bit (arXiv:2407.18490, §III.D.2). -/
theorem repCheck_self (p : 𝓔.RepIndex) :
    𝓔.repCheck p ⟨p.val.2, 𝓔.notMem_punct_of_mem p.property.1⟩ = 1 := by
  simp [repCheck]

omit [Fintype nA] [DecidableEq τ] in
/-- A repetition check vanishes outside the hyperedges. -/
theorem repCheck_eq_zero_of_notMem (p : 𝓔.RepIndex) (j : {j // j ∉ 𝓔.punct}) (hj : j.val ∉ IA) :
    𝓔.repCheck p j = 0 := by
  simp only [repCheck, ite_eq_right_iff]
  rintro (h | h)
  · exact (hj (h ▸ 𝓔.subset _ p.property.1)).elim
  · exact (hj (h ▸ 𝓔.subset _ (𝓔.root_mem _))).elim

omit [DecidableEq rA] [DecidableEq τ] in
/-- **The row dependencies of the ancilla check matrix** (arXiv:2407.18490, proof of Theorem
`theorem:horizontal_PPMs_FT`, "`H₂'` is still full-rank"). For an information set `I_A` of
`ker A` containing the hyperedges, a vector `y` with `A'ᵀ y = 0` vanishes on the repetition
checks and satisfies `Aᵀ y = 0` on the checks of `A`. -/
theorem ker_ancillaCheck_transpose {A : Matrix rA nA F2}
    (hA : (LinearCode.ofCheck A).IsInfoSet IA) {y : rA ⊕ 𝓔.RepIndex → F2}
    (hy : (𝓔.ancillaCheck A)ᵀ *ᵥ y = 0) :
    Aᵀ *ᵥ (fun r ↦ y (Sum.inl r)) = 0 ∧ ∀ p, y (Sum.inr p) = 0 := by
  classical
  have happ : ∀ j : {j // j ∉ 𝓔.punct},
      ∑ r, A r j.val * y (Sum.inl r) + ∑ p, 𝓔.repCheck p j * y (Sum.inr p) = 0 := by
    intro j
    have := congrFun hy j
    simpa [Matrix.mulVec, dotProduct, ancillaCheck, punctureAugment, Fintype.sum_sum_type]
      using this
  set u := Aᵀ *ᵥ (fun r ↦ y (Sum.inl r)) with hu
  have hu_apply : ∀ c, u c = ∑ r, A r c * y (Sum.inl r) := by
    intro c
    simp [hu, Matrix.mulVec, dotProduct]
  -- `u` vanishes outside `I_A`
  have hout : ∀ c, c ∉ IA → u c = 0 := by
    intro c hc
    have hcS : c ∉ 𝓔.punct := fun h ↦ hc (𝓔.mem_punct.1 h).1
    have := happ ⟨c, hcS⟩
    have h0 : ∑ p, 𝓔.repCheck p ⟨c, hcS⟩ * y (Sum.inr p) = 0 :=
      Finset.sum_eq_zero fun p _ ↦ by rw [𝓔.repCheck_eq_zero_of_notMem p ⟨c, hcS⟩ hc, zero_mul]
    rw [h0, add_zero] at this
    rw [hu_apply]
    exact this
  -- `u` is orthogonal to `ker A`, and `I_A` is an information set
  have horth : ∀ x ∈ LinearCode.ofCheck A, u ⬝ᵥ x = 0 := by
    intro x hx
    rw [hu, dotProduct_comm, dotProduct_mulVec, vecMul_transpose,
      LinearCode.mem_ofCheck.1 hx, zero_dotProduct]
  have hu0 : u = 0 := by
    funext i
    by_cases hi : i ∈ IA
    · classical
      obtain ⟨x, hx, hxv⟩ := hA.2 fun k : IA ↦ if k.val = i then 1 else 0
      have h := horth x hx
      rw [dotProduct, Finset.sum_eq_single i] at h
      · have hxi : x i = 1 := by simpa using hxv ⟨i, hi⟩
        simpa [hxi] using h
      · intro c _ hci
        by_cases hc : c ∈ IA
        · have : x c = 0 := by simpa [hci] using hxv ⟨c, hc⟩
          rw [this, mul_zero]
        · rw [hout c hc, zero_mul]
      · simp
    · exact hout i hi
  refine ⟨hu0, fun p ↦ ?_⟩
  have := happ ⟨p.val.2, 𝓔.notMem_punct_of_mem p.property.1⟩
  have h1 : ∑ r, A r p.val.2 * y (Sum.inl r) = 0 := by
    rw [← hu_apply, hu0, Pi.zero_apply]
  rw [h1, zero_add, Finset.sum_eq_single p (fun p' _ hp' ↦ by
    rw [𝓔.repCheck_eq_zero_of_ne p p' hp', zero_mul]) (by simp), 𝓔.repCheck_self, one_mul]
    at this
  exact this

omit [DecidableEq rA] [DecidableEq τ] in
/-- **The ancilla's transposed classical code has distance at least that of `A`**
(arXiv:2407.18490, proof of Theorem `theorem:horizontal_PPMs_FT`): for an information set `I_A`
of `ker A` containing the hyperedges, `d(ker Aᵀ) ≤ d(ker A'ᵀ)`. For full-rank `A` both are `⊤`
(the source's "`H₂'` is still full-rank"). -/
theorem minDist_transpose_le_ancillaCheck {A : Matrix rA nA F2}
    (hA : (LinearCode.ofCheck A).IsInfoSet IA) :
    ClassicalCode.minDist (LinearCode.ofCheck Aᵀ : Set (rA → F2)) ≤
      ClassicalCode.minDist (LinearCode.ofCheck (𝓔.ancillaCheck A)ᵀ :
        Set (rA ⊕ 𝓔.RepIndex → F2)) := by
  refine ENat.forall_natCast_le_iff_le.1 fun d hd ↦ ?_
  rw [LinearCode.natCast_le_minDist_iff] at hd ⊢
  intro y hy hy0
  obtain ⟨h1, h2⟩ := 𝓔.ker_ancillaCheck_transpose hA (LinearCode.mem_ofCheck.1 hy)
  have hy1 : (fun r ↦ y (Sum.inl r)) ≠ 0 := by
    intro h
    apply hy0
    funext q
    rcases q with r | p
    · exact congrFun h r
    · exact h2 p
  refine (hd _ (LinearCode.mem_ofCheck.2 h1) hy1).trans ?_
  rw [hammingNorm, hammingNorm, ← card_map ⟨Sum.inl, Sum.inl_injective⟩]
  refine card_le_card fun q hq ↦ ?_
  obtain ⟨r, hr, rfl⟩ := mem_map.1 hq
  exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hr).2⟩

/-! ### The homomorphic CNOT does not increase weights -/

omit [Fintype rA] [Fintype nA] [Fintype rB] [Fintype nB] [DecidableEq τ] in
/-- The entries of `ppmMap`: it identifies the qubits with equal coordinates (arXiv:2407.18490,
proof of Theorem `theorem:horizontal_PPMs_FT`, "`γ₁` identifies qubits with the same
coordinates"). Any two nonzero entries in one row are equal. -/
theorem ppmMap_row_unique (q : (nA × nB) ⊕ (rA × rB))
    (a a' : ({j // j ∉ 𝓔.punct} × nB) ⊕ ((rA ⊕ 𝓔.RepIndex) × rB))
    (ha : (𝓔.ppmMap : Matrix _ _ F2) q a ≠ 0) (ha' : (𝓔.ppmMap : Matrix _ _ F2) q a' ≠ 0) :
    a = a' := by
  rcases q with ⟨x, b⟩ | ⟨r, c⟩ <;> rcases a with ⟨j, b₁⟩ | ⟨z | z, c₁⟩ <;>
    rcases a' with ⟨j', b₂⟩ | ⟨z' | z', c₂⟩ <;>
    simp_all [ppmMap, hgpQubitMap, punctureProj, Matrix.one_apply, Subtype.ext_iff]

omit [Fintype rA] [Fintype nA] [Fintype rB] [Fintype nB] [DecidableEq τ] in
/-- Any two nonzero entries in one column of `ppmMap` are equal. -/
theorem ppmMap_col_unique (a : ({j // j ∉ 𝓔.punct} × nB) ⊕ ((rA ⊕ 𝓔.RepIndex) × rB))
    (q q' : (nA × nB) ⊕ (rA × rB))
    (hq : (𝓔.ppmMap : Matrix _ _ F2) q a ≠ 0) (hq' : (𝓔.ppmMap : Matrix _ _ F2) q' a ≠ 0) :
    q = q' := by
  rcases q with ⟨x, b⟩ | ⟨r, c⟩ <;> rcases q' with ⟨x', b'⟩ | ⟨r', c'⟩ <;>
    rcases a with ⟨j, b₁⟩ | ⟨z | z, c₁⟩ <;>
    simp_all [ppmMap, hgpQubitMap, punctureProj, Matrix.one_apply]

/-- A vector with at most one nonzero coordinate has weight at most one (used for the row and
column weights of `ppmMap`, arXiv:2407.18490, proof of Theorem `theorem:horizontal_PPMs_FT`). -/
theorem hammingNorm_le_one_of_unique {α : Type*} [Fintype α] (f : α → F2)
    (h : ∀ a a', f a ≠ 0 → f a' ≠ 0 → a = a') : hammingNorm f ≤ 1 :=
  card_le_one.2 fun a ha a' ha' ↦ h a a' (mem_filter.1 ha).2 (mem_filter.1 ha').2

omit [DecidableEq τ] in
/-- **Data `X` errors are copied to the ancilla without increasing their weight**
(arXiv:2610.10731, proof of Prop. `prop:fd`): `|γᵀ e| ≤ |e|`. -/
theorem hammingNorm_ppmMap_transpose_mulVec_le (e : (nA × nB) ⊕ (rA × rB) → F2) :
    hammingNorm ((𝓔.ppmMap : Matrix _ _ F2)ᵀ *ᵥ e) ≤ hammingNorm e := by
  have := SmallSetFlip.hammingNorm_mulVec_le (Δ := 1) (𝓔.ppmMap : Matrix _ _ F2)ᵀ
    (fun q ↦ hammingNorm_le_one_of_unique _ fun a a' ha ha' ↦ 𝓔.ppmMap_row_unique q a a' ha ha')
    e
  omega

omit [DecidableEq τ] in
/-- **Ancilla `Z` errors are copied back to the data without increasing their weight**
(arXiv:2610.10731, proof of Prop. `prop:fd`): `|γ δ| ≤ |δ|`. -/
theorem hammingNorm_ppmMap_mulVec_le
    (δ : ({j // j ∉ 𝓔.punct} × nB) ⊕ ((rA ⊕ 𝓔.RepIndex) × rB) → F2) :
    hammingNorm ((𝓔.ppmMap : Matrix ((nA × nB) ⊕ (rA × rB)) _ F2) *ᵥ δ) ≤ hammingNorm δ := by
  have := SmallSetFlip.hammingNorm_mulVec_le (Δ := 1)
    (𝓔.ppmMap : Matrix ((nA × nB) ⊕ (rA × rB)) _ F2)
    (fun a ↦ hammingNorm_le_one_of_unique _ fun q q' hq hq' ↦ 𝓔.ppmMap_col_unique a q q' hq hq')
    δ
  omega

/-! ### Fault distances of the gadgets -/

variable {A : Matrix rA nA F2} (hA : (LinearCode.ofCheck A).IsInfoSet IA) (B : Matrix rB nB F2)

include hA in
/-- **`X`-type fault distance of a homomorphic measurement on `hgp A B` through `ppmMap`**
(arXiv:2407.18490, Theorem `theorem:horizontal_PPMs_FT`, `X` part; arXiv:2610.10731, Prop.
`prop:fd`). For any read-out ancilla `Z`-logical `z'` (any vector of the dual of the ancilla
`X`-stabilizers), the least weight of an undetected harmful set of `X` faults is at least
`min(d(ker B), d(ker Aᵀ))`, the Tillich–Zémor bound on the `X`-distance of `hgp A B`.

**Scope restriction (one read-out logical):** see the module docstring and
`docs/paper-gaps/xu24_hgp_homomorphic_gadgets.tex`. -/
theorem le_xFaultDist {z' : ({j // j ∉ 𝓔.punct} × nB) ⊕ ((rA ⊕ 𝓔.RepIndex) × rB) → F2}
    (hz' : z' ∈ (CSSCode.hgp (𝓔.ancillaCheck A) B).C_X.dual) :
    min (ClassicalCode.minDist (LinearCode.ofCheck B : Set (nB → F2)))
        (ClassicalCode.minDist (LinearCode.ofCheck Aᵀ : Set (rA → F2))) ≤
      HomMeasFault.xFaultDist (hgpHZ A B) (CSSCode.hgp A B).C_X
        (hgpHZ (𝓔.ancillaCheck A) B) 𝓔.ppmMapᵀ z' := by
  classical
  rw [HomMeasFault.xFaultDist_eq_min _ _ _ _ _ fun _ hs ↦
    𝓔.ppmMap_transpose_mulVec_mem B hs hz']
  refine le_min ?_ ?_
  · -- the data `X`-distance
    refine (CSSCode.min_minDist_le_xDistance_hgp A B).trans (HomMeasFault.le_dataDist _ _ ?_)
    intro x hx hxS
    refine iInf_le (fun x : {x // x ∈ (CSSCode.hgp A B).C_Z.dual ∧
      x ∉ (CSSCode.hgp A B).C_X} ↦ (hammingNorm x.val : ℕ∞)) ⟨x, ?_, hxS⟩
    rw [CSSCode.hgp, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
    exact hx
  · -- `d_X` through the ancilla `X`-distance
    refine le_trans ?_ ((CSSCode.min_minDist_le_xDistance_hgp (𝓔.ancillaCheck A) B).trans
      (HomMeasFault.le_dX _ _ _ (𝓔.hammingNorm_ppmMap_transpose_mulVec_le) ?_))
    · exact min_le_min le_rfl (𝓔.minDist_transpose_le_ancillaCheck hA)
    · intro v hv hzv
      refine iInf_le (fun x : {x // x ∈ (CSSCode.hgp (𝓔.ancillaCheck A) B).C_Z.dual ∧
        x ∉ (CSSCode.hgp (𝓔.ancillaCheck A) B).C_X} ↦ (hammingNorm x.val : ℕ∞)) ⟨v, ?_, ?_⟩
      · rw [CSSCode.hgp, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator,
          LinearCode.mem_ofCheck]
        exact hv
      · intro hvX
        have := LinearCode.mem_dual.1 hz' v hvX
        rw [dotProduct_comm] at this
        rw [this] at hzv
        exact zero_ne_one hzv

/-- **`Z`-type fault distance of a homomorphic measurement on `hgp A B` through `ppmMap`**
(arXiv:2407.18490, Theorem `theorem:horizontal_PPMs_FT`, `Z` part; arXiv:2610.10731, Prop.
`prop:fd`, eq. `eq:dZ`). For every space `T` of `Z`-operators acting trivially that contains the
`Z`-stabilizers of `hgp A B` (in the source `T = rowspace H_Z + W`), the least weight of an
undetected harmful set of `Z` faults is at least `min(d(ker A), d(ker Bᵀ))`, the
Tillich–Zémor bound on the `Z`-distance of `hgp A B`; this is the source's `d_Z ≥ d`.

**Scope restriction (one read-out logical):** see the module docstring and
`docs/paper-gaps/xu24_hgp_homomorphic_gadgets.tex`. -/
theorem le_zFaultDist (T : Submodule F2 ((nA × nB) ⊕ (rA × rB) → F2))
    (hT : (CSSCode.hgp A B).C_Z ≤ T) :
    min (ClassicalCode.minDist (LinearCode.ofCheck A : Set (nA → F2)))
        (ClassicalCode.minDist (LinearCode.ofCheck Bᵀ : Set (rB → F2))) ≤
      HomMeasFault.zFaultDist (hgpHX A B) (hgpHX (𝓔.ancillaCheck A) B) 𝓔.ppmMapᵀ T := by
  classical
  refine (CSSCode.min_minDist_le_zDistance_hgp A B).trans
    (HomMeasFault.le_zFaultDist _ _ _ _ (fun δ ↦ ?_) fun v hv hvT ↦ ?_)
  · rw [transpose_transpose]
    exact 𝓔.hammingNorm_ppmMap_mulVec_le δ
  · refine iInf_le (fun x : {x // x ∈ (CSSCode.hgp A B).C_X.dual ∧
      x ∉ (CSSCode.hgp A B).C_Z} ↦ (hammingNorm x.val : ℕ∞)) ⟨v, ?_, fun h ↦ hvT (hT h)⟩
    rw [CSSCode.hgp, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
    exact hv

include hA in
omit [DecidableEq τ] in
/-- **`X`-type fault distance of the grid Pauli product measurement** (arXiv:2407.18490, Alg.
`alg:HGP_grid_PPMs`, step 5, `X` part; arXiv:2610.10731, Prop. `prop:fd`): reading out the grid
ancilla operator, the least weight of an undetected harmful set of `X` faults is at least
`min(d(ker B), d(ker Aᵀ))`. The horizontal read-out `ancillaZ` is covered by `le_xFaultDist`
with `ancillaZ_mem`.

**Scope restriction (one read-out logical):** see the module docstring and
`docs/paper-gaps/xu24_hgp_homomorphic_gadgets.tex`. -/
theorem le_xFaultDist_gridAncillaZ {IB : Finset nB} {σ : Type*} (F : σ → Finset nB) (t : τ)
    (s : σ) :
    min (ClassicalCode.minDist (LinearCode.ofCheck B : Set (nB → F2)))
        (ClassicalCode.minDist (LinearCode.ofCheck Aᵀ : Set (rA → F2))) ≤
      HomMeasFault.xFaultDist (hgpHZ A B) (CSSCode.hgp A B).C_X
        (hgpHZ (𝓔.ancillaCheck A) B) 𝓔.ppmMapᵀ (𝓔.gridAncillaZ hA F IB t s) :=
  by classical exact 𝓔.le_xFaultDist hA B (𝓔.gridAncillaZ_mem hA B F t s)

include hA in
/-- **The fault distance of a homomorphic measurement on `hgp A B` through `ppmMap` is at least
the distance bound of the data code** (arXiv:2407.18490, Theorem `theorem:horizontal_PPMs_FT`:
"the logical Steane measurement circuit is fault-tolerant"; arXiv:2610.10731, Prop. `prop:fd`).
A combined fault set is a pair of an `X` part and a `Z` part, undetected when both are and
harmful when one is, weighed by the total number of faults. For any read-out logical `z'` in the
dual of the ancilla `X`-stabilizers and any `T ⊇ C_Z`, its least weight is at least
`min(d(ker B), d(ker Aᵀ), d(ker A), d(ker Bᵀ))`, which is `d = min(d_A, d_B)` for full-rank `A`
and `B`.

**Scope restriction (one read-out logical, the fault model of Prop. `prop:fd`):** see the module
docstring and `docs/paper-gaps/xu24_hgp_homomorphic_gadgets.tex`. -/
theorem le_faultDist {z' : ({j // j ∉ 𝓔.punct} × nB) ⊕ ((rA ⊕ 𝓔.RepIndex) × rB) → F2}
    (hz' : z' ∈ (CSSCode.hgp (𝓔.ancillaCheck A) B).C_X.dual)
    (T : Submodule F2 ((nA × nB) ⊕ (rA × rB) → F2)) (hT : (CSSCode.hgp A B).C_Z ≤ T) :
    min (min (ClassicalCode.minDist (LinearCode.ofCheck B : Set (nB → F2)))
        (ClassicalCode.minDist (LinearCode.ofCheck Aᵀ : Set (rA → F2))))
      (min (ClassicalCode.minDist (LinearCode.ofCheck A : Set (nA → F2)))
        (ClassicalCode.minDist (LinearCode.ofCheck Bᵀ : Set (rB → F2)))) ≤
      ⨅ (p : (((nA × nB) ⊕ (rA × rB) → F2) × ((nA × nB) ⊕ (rA × rB) → F2) ×
          (({j // j ∉ 𝓔.punct} × nB) ⊕ ((rA ⊕ 𝓔.RepIndex) × rB) → F2)) ×
          ((({j // j ∉ 𝓔.punct} × nB) ⊕ ((rA ⊕ 𝓔.RepIndex) × rB) → F2) ×
          (({j // j ∉ 𝓔.punct} × nB) ⊕ ((rA ⊕ 𝓔.RepIndex) × rB) → F2) ×
          ((nA × nB) ⊕ (rA × rB) → F2)))
        (_ : (HomMeasFault.XUndetected (hgpHZ A B) (hgpHZ (𝓔.ancillaCheck A) B) 𝓔.ppmMapᵀ p.1 ∧
            HomMeasFault.ZUndetected (hgpHX A B) (hgpHX (𝓔.ancillaCheck A) B) 𝓔.ppmMapᵀ
              p.2) ∧
          (HomMeasFault.XHarmful (CSSCode.hgp A B).C_X 𝓔.ppmMapᵀ z' p.1 ∨
            HomMeasFault.ZHarmful 𝓔.ppmMapᵀ T p.2)),
        ((HomMeasFault.xWeight p.1 +
          (hammingNorm p.2.1 + hammingNorm p.2.2.1 + hammingNorm p.2.2.2) : ℕ) : ℕ∞) := by
  classical
  rw [HomMeasFault.faultDist_eq_min_of_split _ _ _ _ HomMeasFault.xWeight
    (fun c ↦ hammingNorm c.1 + hammingNorm c.2.1 + hammingNorm c.2.2)]
  · exact min_le_min (𝓔.le_xFaultDist hA B hz') (𝓔.le_zFaultDist B T hT)
  · simp [HomMeasFault.XUndetected]
  · simp [HomMeasFault.ZUndetected]
  · intro p; omega
  · intro p; omega
  · intro a; simp
  · intro b; simp [HomMeasFault.xWeight]

end HorizontalHyperedges
