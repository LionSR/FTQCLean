/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Phantom.InterblockGeneral
import FTQCLean.ForMathlib.Combinatorics.Latin.BipartiteEdgeColoring

/-!
# Constant-in-block-count depth for residual logical permutations on phantom codeblocks

arXiv:2601.20927 (phantom codes), Remark `remark:phantom_css_interblock_cnot_circuits`: any
permutation of the logical qubits across `B` phantom codeblocks, each encoding `k` logical qubits,
can be implemented in physical depth independent of `B` (`8k + 8` in the source). Combined with
`CSSCode.MultiBlock.exists_isLogicalPerm_mul_achievable` (depth `4 (2^a - 1)` up to a residual
permutation), this removes the residual logical permutation from
Thm. `thm:phantom_css_interblock_cnot_circuits`.

We prove the strictly sharper bound `8k` (for every finite type `β` of blocks and finite type `lam`
of `k = Fintype.card lam` logical qubits per block):

1. **König / Birkhoff lane-routing decomposition** (`exists_lane_routing`): viewing
   `σ : Equiv.Perm (β × lam)` as a `k`-regular bipartite multigraph on `β ⊔ β`,
   `BipartiteEdgeColoring.exists_proper_of_regular` decomposes `σ = R.trans (M.trans L)` where `R`
   and `L` are in-block lane permutations (depth `0`) and `M (b, l) = (π l b, l)` permutes the
   blocks independently on each lane `l : lam`.
2. **Factoring into two involutions** (`exists_involution_mul_involution`): every permutation
   `π : Equiv.Perm β` on a finite type is a product of two involutions `τ₁, τ₂`.
3. **Depth `4` for any single-lane block involution** (`achievable_four_singleLaneInvolution`):
   partitioning `β` into fixed blocks and matched pairs `{b, τ b}`, on each matched pair the
   single-lane swap `[[1 + E, E], [E, 1 + E]]` factors over `𝔽₂` as
   `[[1, 1], [0, 1]] * [[1, 0], [E, 1]] * [[1, 1], [0, 1]]` of depth `1 + 2 + 1 = 4` (using
   `achievable_matchBlock` for the outer transversal layers and `achievable_round` for the middle
   factor).
4. **Total depth `8k`** (`achievable_of_isLogicalPerm`): every `IsLogicalPerm P` on `β` blocks has
   `Achievable (8 * Fintype.card lam) P` (independent of `Fintype.card β`).
5. **Full `CNOT` synthesis with no residual permutation** (`achievable_of_isUnit`): every
   invertible logical `CNOT` circuit `X` on `2^a` blocks satisfies
   `Achievable (4 * (2 ^ a - 1) + 8 * Fintype.card lam) X`.

**Scope restriction (depth model):** depth is counted in the matrix model
`CSSCode.MultiBlock.Achievable` (transversal layer one, in-block layer zero), as in
`Codes/Phantom/InterblockMulti.lean` and `Codes/Phantom/InterblockGeneral.lean`.
-/

open Finset Matrix

namespace CSSCode

namespace MultiBlock

section PermTwoInvolutions

/-- A finite permutation supported on `S` is a product of two involutions supported on `S`. -/
private theorem exists_involution_mul_involution_of_support {β : Type*} [Finite β] :
    ∀ (n : ℕ) (S : Finset β), #S ≤ n → ∀ (π : Equiv.Perm β), (∀ b ∉ S, π b = b) →
      ∃ τ₁ τ₂ : Equiv.Perm β, Function.Involutive τ₁ ∧ Function.Involutive τ₂ ∧
        (∀ b ∉ S, τ₁ b = b) ∧ (∀ b ∉ S, τ₂ b = b) ∧ π = τ₁ * τ₂
  | 0, S, hS, π, hπ => by
    have hS0 : S = ∅ := card_eq_zero.1 (Nat.eq_zero_of_le_zero hS)
    have h1 : π = 1 := Equiv.ext fun b => by rw [hπ b (by simp [hS0])]; rfl
    exact ⟨1, 1, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, by simp [h1]⟩
  | n + 1, S, hS, π, hπ => by
    classical
    have := Fintype.ofFinite β
    by_cases hall : ∀ b ∈ S, π b = b
    · have h1 : π = 1 := Equiv.ext fun b => by
        by_cases hb : b ∈ S
        · exact hall b hb
        · exact hπ b hb
      exact ⟨1, 1, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, by simp [h1]⟩
    · push Not at hall
      obtain ⟨a, haS, ha⟩ := hall
      have hper : ∃ m : ℕ, 0 < m ∧ (π ^ m) a = a := by
        have hfin : IsOfFinOrder π := isOfFinOrder_of_finite π
        refine ⟨orderOf π, orderOf_pos_iff.2 hfin, ?_⟩
        rw [pow_orderOf_eq_one]; rfl
      let m := Nat.find hper
      have hm_pos : 0 < m := (Nat.find_spec hper).1
      have hm_fix : (π ^ m) a = a := (Nat.find_spec hper).2
      have hm_min : ∀ k, 0 < k → k < m → (π ^ k) a ≠ a := fun k hk0 hkm => by
        intro hfix
        exact Nat.find_min hper hkm ⟨hk0, hfix⟩
      let c : Fin m → β := fun i => (π ^ i.val) a
      have hc_inj : Function.Injective c := by
        intro i j hij
        by_contra hne
        have hlt_or : i.val < j.val ∨ j.val < i.val := lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
        have haux : ∀ u v : Fin m, u.val < v.val → c u = c v → False := by
          intro u v huv hcv
          have hsub : (π ^ (v.val - u.val)) a = a := by
            have h1 : (π ^ u.val) ((π ^ (v.val - u.val)) a) = (π ^ u.val) a := by
              change ((π ^ u.val) * (π ^ (v.val - u.val))) a = (π ^ u.val) a
              rw [← pow_add, Nat.add_sub_of_le huv.le]
              exact hcv.symm
            exact (π ^ u.val).injective h1
          exact hm_min (v.val - u.val) (by omega) (by omega) hsub
        rcases hlt_or with h | h
        · exact haux i j h hij
        · exact haux j i h hij.symm
      have hc_step : ∀ i : Fin m, π (c i) = c ⟨(i.val + 1) % m, Nat.mod_lt _ hm_pos⟩ := by
        intro i
        have hpow : π (c i) = (π ^ (i.val + 1)) a := by
          change (π * π ^ i.val) a = (π ^ (i.val + 1)) a
          rw [pow_succ']
        rw [hpow]
        by_cases hlt : i.val + 1 < m
        · simp only [c, Nat.mod_eq_of_lt hlt]
        · have heq : i.val + 1 = m := by omega
          simp only [c, heq, Nat.mod_self, pow_zero, Equiv.Perm.coe_one, id_eq]
          exact hm_fix
      have hc_mem : ∀ i : Fin m, c i ∈ S := by
        intro i
        have : ∀ k : ℕ, (π ^ k) a ∈ S := by
          intro k
          induction k with
          | zero => simpa using haS
          | succ k ih =>
            have hstep : (π ^ (k + 1)) a = π ((π ^ k) a) := by
              rw [pow_succ']; rfl
            rw [hstep]
            by_contra hnot
            have hfix := hπ (π ((π ^ k) a)) hnot
            have hinj := π.injective hfix
            exact hnot (hinj.symm ▸ ih)
        exact this i.val
      -- Build the two involutions on `Fin m`: `r1 i = m - 1 - i` and `r2 i = (m - i) % m`.
      let r1 : Fin m → Fin m := fun i => ⟨m - 1 - i.val, by omega⟩
      let r2 : Fin m → Fin m := fun i => ⟨(m - i.val) % m, Nat.mod_lt _ hm_pos⟩
      have hr1_inv : Function.Involutive r1 := fun i => Fin.ext (by dsimp [r1]; omega)
      have hr2_inv : Function.Involutive r2 := fun i => by
        refine Fin.ext ?_
        dsimp [r2]
        rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
        · simp [hi0]
        · have h1 : m - i.val < m := by omega
          rw [Nat.mod_eq_of_lt h1]
          have h2 : m - (m - i.val) = i.val := by omega
          rw [h2, Nat.mod_eq_of_lt i.isLt]
      have hr2_r1 : ∀ i : Fin m, r2 (r1 i) = ⟨(i.val + 1) % m, Nat.mod_lt _ hm_pos⟩ := fun i => by
        refine Fin.ext ?_
        dsimp [r1, r2]
        congr 1
        omega
      -- Lift any involution `r : Fin m → Fin m` along `c` to an involution on `β` fixing `Cᶜ`.
      let C : Finset β := univ.image c
      have hC_sub : C ⊆ S := by
        intro x hx
        rcases mem_image.1 hx with ⟨i, _, rfl⟩
        exact hc_mem i
      have haC : a ∈ C := mem_image.2 ⟨⟨0, hm_pos⟩, mem_univ _, by simp [c]⟩
      have hlift : ∀ r : Fin m → Fin m, Function.Involutive r →
          ∃ α : Equiv.Perm β, Function.Involutive α ∧
            (∀ i : Fin m, α (c i) = c (r i)) ∧ (∀ b ∉ C, α b = b) := by
        intro r hr
        let f : β → β := fun b =>
          if h : ∃ i : Fin m, c i = b then c (r h.choose) else b
        have hf_c : ∀ i : Fin m, f (c i) = c (r i) := by
          intro i
          have hex : ∃ j : Fin m, c j = c i := ⟨i, rfl⟩
          simp only [f, hex, ↓reduceDIte]
          rw [hc_inj hex.choose_spec]
        have hf_not : ∀ b ∉ C, f b = b := by
          intro b hb
          have hnot : ¬ ∃ i : Fin m, c i = b := by
            rintro ⟨i, rfl⟩; exact hb (mem_image.2 ⟨i, mem_univ _, rfl⟩)
          simp only [f, hnot, ↓reduceDIte]
        have hf_inv : Function.Involutive f := by
          intro b
          by_cases hb : b ∈ C
          · rcases mem_image.1 hb with ⟨i, _, rfl⟩
            rw [hf_c, hf_c, hr i]
          · rw [hf_not b hb, hf_not b hb]
        exact ⟨⟨f, f, hf_inv, hf_inv⟩, hf_inv, hf_c, hf_not⟩
      obtain ⟨α₁, hα₁_inv, hα₁_c, hα₁_not⟩ := hlift r1 hr1_inv
      obtain ⟨α₂, hα₂_inv, hα₂_c, hα₂_not⟩ := hlift r2 hr2_inv
      let π' : Equiv.Perm β := (α₂ * α₁)⁻¹ * π
      have hπ'_fix : ∀ b ∉ S \ C, π' b = b := by
        intro b hb
        by_cases hbC : b ∈ C
        · rcases mem_image.1 hbC with ⟨i, _, rfl⟩
          have hα : (α₂ * α₁) (c i) = π (c i) := by
            change α₂ (α₁ (c i)) = π (c i)
            rw [hα₁_c, hα₂_c, hr2_r1, hc_step]
          change (α₂ * α₁)⁻¹ (π (c i)) = c i
          rw [← hα]
          exact (α₂ * α₁).symm_apply_apply (c i)
        · have hbS : b ∉ S := fun h => hb (mem_sdiff.2 ⟨h, hbC⟩)
          have hpb : π b = b := hπ b hbS
          have hαb : (α₂ * α₁) b = b := by
            change α₂ (α₁ b) = b; rw [hα₁_not b hbC, hα₂_not b hbC]
          change (α₂ * α₁)⁻¹ (π b) = b
          rw [hpb]
          conv_lhs => rw [← hαb]
          exact (α₂ * α₁).symm_apply_apply b
      have hcard_lt : #(S \ C) ≤ n := by
        have hsub : S \ C ⊆ S.erase a := by
          intro b hb
          rw [mem_sdiff] at hb
          exact mem_erase.2 ⟨fun h => hb.2 (h ▸ haC), hb.1⟩
        have h1 := card_le_card hsub
        rw [card_erase_of_mem haS] at h1
        have hpos : 0 < #S := card_pos.2 ⟨a, haS⟩
        omega
      obtain ⟨τ₁', τ₂', hτ₁'_inv, hτ₂'_inv, hτ₁'_fix, hτ₂'_fix, hπ'_eq⟩ :=
        exists_involution_mul_involution_of_support n (S \ C) hcard_lt π' hπ'_fix
      -- `α₂, α₁` are supported in `C`, while `τ₁', τ₂'` are supported in `S \ C`, so they commute.
      have hcomm : ∀ (α τ : Equiv.Perm β), (∀ b ∉ C, α b = b) → (∀ b ∉ S \ C, τ b = b) →
          α * τ = τ * α := by
        intro α τ hα hτ
        ext b
        change α (τ b) = τ (α b)
        by_cases hbC : b ∈ C
        · have hτb : τ b = b := hτ b (fun h => (mem_sdiff.1 h).2 hbC)
          have hαbC : α b ∈ C := by
            by_contra hnot
            have := hα (α b) hnot
            exact hnot ((α.injective this).symm ▸ hbC)
          rw [hτb, hτ (α b) (fun h => (mem_sdiff.1 h).2 hαbC)]
        · have hαb : α b = b := hα b hbC
          have hτbC : τ b ∉ C := by
            intro hmem
            have h1 := hτ (τ b) (fun h => (mem_sdiff.1 h).2 hmem)
            exact hbC (τ.injective h1 ▸ hmem)
          rw [hαb, hα (τ b) hτbC]
      have hmul_inv : ∀ (α τ : Equiv.Perm β), Function.Involutive α → Function.Involutive τ →
          α * τ = τ * α → Function.Involutive (α * τ) := by
        intro α τ hα hτ hc x
        have hsq : (α * τ) * (α * τ) = 1 := by
          calc (α * τ) * (α * τ) = α * (τ * α) * τ := by simp [mul_assoc]
            _ = α * (α * τ) * τ := by rw [← hc]
            _ = (α * α) * (τ * τ) := by simp [mul_assoc]
            _ = 1 * 1 := by
                congr 1
                · exact Equiv.ext fun b => hα b
                · exact Equiv.ext fun b => hτ b
            _ = 1 := mul_one 1
        change ((α * τ) * (α * τ)) x = x
        rw [hsq]; rfl
      refine ⟨α₂ * τ₁', α₁ * τ₂',
        hmul_inv α₂ τ₁' hα₂_inv hτ₁'_inv (hcomm α₂ τ₁' hα₂_not hτ₁'_fix),
        hmul_inv α₁ τ₂' hα₁_inv hτ₂'_inv (hcomm α₁ τ₂' hα₁_not hτ₂'_fix),
        fun b hb => by
          have hbC : b ∉ C := fun h => hb (hC_sub h)
          change α₂ (τ₁' b) = b
          rw [hτ₁'_fix b (fun h => hb (mem_sdiff.1 h).1), hα₂_not b hbC],
        fun b hb => by
          have hbC : b ∉ C := fun h => hb (hC_sub h)
          change α₁ (τ₂' b) = b
          rw [hτ₂'_fix b (fun h => hb (mem_sdiff.1 h).1), hα₁_not b hbC],
        ?_⟩
      calc π = (α₂ * α₁) * π' := (mul_inv_cancel_left (α₂ * α₁) π).symm
        _ = (α₂ * α₁) * (τ₁' * τ₂') := by rw [hπ'_eq]
        _ = α₂ * (α₁ * τ₁') * τ₂' := by simp [mul_assoc]
        _ = α₂ * (τ₁' * α₁) * τ₂' := by rw [hcomm α₁ τ₁' hα₁_not hτ₁'_fix]
        _ = (α₂ * τ₁') * (α₁ * τ₂') := by simp [mul_assoc]

/-- **Every permutation of a finite type is a product of two involutions.** -/
theorem exists_involution_mul_involution {β : Type*} [Finite β] (π : Equiv.Perm β) :
    ∃ τ₁ τ₂ : Equiv.Perm β, Function.Involutive τ₁ ∧ Function.Involutive τ₂ ∧ π = τ₁ * τ₂ := by
  have := Fintype.ofFinite β
  obtain ⟨τ₁, τ₂, h₁, h₂, -, -, h⟩ :=
    exists_involution_mul_involution_of_support (Fintype.card β) Finset.univ
      (by simp) π (fun _ h => absurd (mem_univ _) h)
  exact ⟨τ₁, τ₂, h₁, h₂, h⟩

end PermTwoInvolutions

variable {lam : Type*} [Fintype lam] [DecidableEq lam]

section PermMatrix

variable {β : Type*} [Fintype β] [DecidableEq β]

/-- The block matrix of a logical permutation `σ : Equiv.Perm (β × lam)`. -/
def permMat (σ : Equiv.Perm (β × lam)) : Matrix β β (Matrix lam lam F2) :=
  (comp β β lam lam F2).symm ((1 : Matrix (β × lam) (β × lam) F2).submatrix σ id)

omit [Fintype lam] [Fintype β] in
theorem comp_permMat (σ : Equiv.Perm (β × lam)) :
    comp β β lam lam F2 (permMat σ) =
      (1 : Matrix (β × lam) (β × lam) F2).submatrix σ id :=
  (comp β β lam lam F2).apply_symm_apply _

omit [Fintype lam] [Fintype β] in
theorem permMat_apply (σ : Equiv.Perm (β × lam)) (i j : β) (k l : lam) :
    permMat σ i j k l = if σ (i, k) = (j, l) then 1 else 0 := by
  have h := congrFun (congrFun (comp_permMat σ) (i, k)) (j, l)
  simpa [comp_apply, Matrix.one_apply] using h

omit [Fintype lam] [Fintype β] in
theorem permMat_one : permMat (1 : Equiv.Perm (β × lam)) = 1 := by
  apply (comp β β lam lam F2).injective
  rw [comp_permMat, comp_one]; rfl

theorem permMat_trans (σ τ : Equiv.Perm (β × lam)) :
    permMat (σ.trans τ) = permMat σ * permMat τ := by
  apply (comp β β lam lam F2).injective
  rw [IsLogicalPerm.comp_mul (comp_permMat σ), comp_permMat, comp_permMat, submatrix_submatrix]
  rfl

/-- An in-block permutation `(b, l) ↦ (b, f b l)` is an in-block layer (`IsInBlock`). -/
def inBlockEquiv (f : β → Equiv.Perm lam) : Equiv.Perm (β × lam) where
  toFun p := (p.1, f p.1 p.2)
  invFun p := (p.1, (f p.1).symm p.2)
  left_inv p := by simp
  right_inv p := by simp

omit [Fintype β] in
theorem isInBlock_permMat_inBlockEquiv (f : β → Equiv.Perm lam) :
    IsInBlock (permMat (inBlockEquiv f)) := by
  refine ⟨fun b => (1 : Matrix lam lam F2).submatrix (f b) id, fun b => ?_, ?_⟩
  · have hdet : ((1 : Matrix lam lam F2).submatrix (f b) id).det =
        Equiv.Perm.sign (f b) := by
      rw [Matrix.det_permute, Matrix.det_one, mul_one]
    rw [hdet]
    have hunit : IsUnit (Equiv.Perm.sign (f b) : F2) :=
      (Units.isUnit (Equiv.Perm.sign (f b))).map (Int.castRingHom F2)
    exact hunit.ne_zero
  · ext i j k l
    rw [permMat_apply]
    by_cases hij : i = j
    · subst hij
      simp [inBlockEquiv, Matrix.one_apply]
    · simp [inBlockEquiv, hij]

/-- A single-lane block permutation: permutes blocks by `π` on lane `l₀` and fixes all other
lanes. -/
def singleLaneEquiv (l₀ : lam) (π : Equiv.Perm β) : Equiv.Perm (β × lam) where
  toFun p := (if p.2 = l₀ then π p.1 else p.1, p.2)
  invFun p := (if p.2 = l₀ then π.symm p.1 else p.1, p.2)
  left_inv p := by
    rcases p with ⟨b, l⟩
    dsimp only
    by_cases h : l = l₀ <;> simp [h]
  right_inv p := by
    rcases p with ⟨b, l⟩
    dsimp only
    by_cases h : l = l₀ <;> simp [h]

omit [Fintype lam] [Fintype β] [DecidableEq β] in
theorem singleLaneEquiv_mul (l₀ : lam) (π₁ π₂ : Equiv.Perm β) :
    (singleLaneEquiv l₀ π₂).trans (singleLaneEquiv l₀ π₁) = singleLaneEquiv l₀ (π₁ * π₂) := by
  ext ⟨b, l⟩ <;> by_cases h : l = l₀ <;> simp [singleLaneEquiv, h]

/-- **Depth `4` for any single-lane block involution** (arXiv:2601.20927,
Remark `remark:phantom_css_interblock_cnot_circuits`): on any finite set of blocks `β`, swapping
lane `l₀` across the disjoint pairs of an involution `τ : Equiv.Perm β` uses at most `4`
transversal layers via `[[1+E, E], [E, 1+E]] = [[1, 1], [0, 1]] [[1, 0], [E, 1]] [[1, 1], [0, 1]]`.
-/
theorem achievable_four_singleLaneInvolution (l₀ : lam) {τ : Equiv.Perm β}
    (hτ : Function.Involutive τ) :
    Achievable 4 (permMat (singleLaneEquiv l₀ τ)) := by
  classical
  let eβ : β ≃ Fin (Fintype.card β) := Fintype.equivFin β
  let β₀ := {b : β // τ b = b}
  let β₁ := {b : β // eβ b < eβ (τ b)}
  let ePart : β₀ ⊕ (β₁ ⊕ β₁) ≃ β :=
    { toFun := fun x => match x with
        | Sum.inl b => b.val
        | Sum.inr (Sum.inl b) => b.val
        | Sum.inr (Sum.inr b) => τ b.val
      invFun := fun b =>
        if h0 : τ b = b then Sum.inl ⟨b, h0⟩
        else if h1 : eβ b < eβ (τ b) then Sum.inr (Sum.inl ⟨b, h1⟩)
        else Sum.inr (Sum.inr ⟨τ b, by
          have hne : eβ (τ b) ≠ eβ b := fun h => h0 (eβ.injective h)
          rw [hτ b]
          exact lt_of_le_of_ne (not_lt.1 h1) hne⟩)
      left_inv := fun x => by
        rcases x with ⟨b, hb⟩ | (⟨b, hb⟩ | ⟨b, hb⟩)
        · simp [hb]
        · have hne : τ b ≠ b := fun h => lt_irrefl _ (h ▸ hb)
          simp [hne, hb]
        · have hne : b ≠ τ b := fun h => by rw [← h] at hb; exact lt_irrefl _ hb
          have hnot : ¬ eβ (τ b) < eβ b := not_lt.2 hb.le
          simp [hτ b, hne, hnot]
      right_inv := fun b => by
        by_cases h0 : τ b = b
        · simp [h0]
        · by_cases h1 : eβ b < eβ (τ b)
          · simp [h0, h1]
          · simp [h0, h1, hτ b] }
  let E : Matrix lam lam F2 := Matrix.of fun i j => if i = l₀ ∧ j = l₀ then 1 else 0
  let I₁ : Matrix β₁ β₁ (Matrix lam lam F2) := 1
  let D_E : Matrix β₁ β₁ (Matrix lam lam F2) := diagonal fun _ => E
  have h1 : Achievable 1 (Matrix.fromBlocks I₁ I₁ 0 I₁) := by
    have hm : matchBlock (Equiv.refl β₁) (fun _ => True) (fun _ => (1 : Matrix lam lam F2)) =
        I₁ := by
      ext b c : 1
      by_cases hbc : b = c
      · subst hbc; simp [matchBlock, I₁]
      · simp [matchBlock, Ne.symm hbc, I₁, hbc]
    have h := achievable_one_of_isTransversal
      (isTransversal_matchBlock (lam := lam) (Equiv.refl β₁) (fun _ => True))
    simpa [hm, I₁] using h
  have h2 : Achievable 2 (Matrix.fromBlocks I₁ 0 D_E I₁) := by
    have hm : matchBlock (Equiv.refl β₁) (fun _ => True) (fun _ => E) = D_E := by
      ext b c : 1
      by_cases hbc : b = c
      · subst hbc; simp [matchBlock, D_E]
      · simp [matchBlock, Ne.symm hbc, D_E, hbc]
    have hup := achievable_round (Equiv.refl β₁) (fun _ : β₁ => E)
    rw [hm] at hup
    have hlo := hup.reindex (Equiv.sumComm β₁ β₁)
    simpa [reindex_apply, fromBlocks_submatrix_sum_swap_sum_swap, I₁] using hlo
  have hprod : Achievable 4
      (Matrix.fromBlocks I₁ I₁ 0 I₁ * Matrix.fromBlocks I₁ 0 D_E I₁ *
        Matrix.fromBlocks I₁ I₁ 0 I₁) := by
    have := (h1.mul h2).mul h1
    simpa using this
  have hmat :
      (Matrix.fromBlocks I₁ I₁ 0 I₁ * Matrix.fromBlocks I₁ 0 D_E I₁ *
        Matrix.fromBlocks I₁ I₁ 0 I₁) =
      Matrix.fromBlocks (diagonal fun _ => 1 + E) D_E D_E (diagonal fun _ => 1 + E) := by
    simp only [fromBlocks_multiply, I₁, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero,
      add_zero, zero_add]
    have h1E : (1 : Matrix β₁ β₁ (Matrix lam lam F2)) + D_E =
        diagonal fun _ => 1 + E := by
      rw [← diagonal_one, ← diagonal_add]
    have h1E1 : (diagonal fun _ : β₁ => (1 : Matrix lam lam F2) + E) + 1 = D_E := by
      have hadd : (1 : Matrix lam lam F2) + E + 1 = E := by
        ext k l
        rw [Matrix.add_apply, Matrix.add_apply, add_right_comm, F2.add_self, zero_add]
      have h1d : (1 : Matrix β₁ β₁ (Matrix lam lam F2)) =
          diagonal fun _ : β₁ => (1 : Matrix lam lam F2) := diagonal_one.symm
      rw [h1d, diagonal_add (fun _ : β₁ => (1 : Matrix lam lam F2) + E)]
      congr 1; funext _; exact hadd
    rw [h1E, add_comm D_E 1, h1E, h1E1]
  rw [hmat] at hprod
  have h0 : Achievable 4 (1 : Matrix β₀ β₀ (Matrix lam lam F2)) :=
    (achievable_zero_of_isInBlock isInBlock_one).mono (by omega)
  have hall := (h0.fromBlocks hprod).reindex ePart
  suffices hEq :
      Matrix.reindex ePart ePart (Matrix.fromBlocks (1 : Matrix β₀ β₀ (Matrix lam lam F2)) 0 0
        (Matrix.fromBlocks (diagonal fun _ => 1 + E) D_E D_E (diagonal fun _ => 1 + E))) =
      permMat (singleLaneEquiv l₀ τ) by
    rwa [hEq] at hall
  have h1E_apply : ∀ k l : lam, ((1 : Matrix lam lam F2) + E) k l =
      if k = l ∧ k ≠ l₀ then 1 else 0 := by
    intro k l
    rw [Matrix.add_apply, Matrix.one_apply]
    change (if k = l then (1 : F2) else 0) + (if k = l₀ ∧ l = l₀ then 1 else 0) = _
    by_cases hkl : k = l <;> by_cases hk : k = l₀
    · subst hkl; subst hk
      simp only [and_self, ite_true, ne_eq, not_true_eq_false, and_false, ite_false]
      decide
    · subst hkl; simp [hk]
    · have : ¬ (k = l₀ ∧ l = l₀) := fun h => hkl (h.1.trans h.2.symm)
      simp [hkl, this]
    · have : ¬ (k = l₀ ∧ l = l₀) := fun h => hkl (h.1.trans h.2.symm)
      simp [hkl, this]
  have h01 : ∀ (a : β₀) (b : β₁), a.val ≠ b.val := fun a b h =>
    lt_irrefl (eβ a.val) (by simpa [← h, a.property] using b.property)
  have h02 : ∀ (a : β₀) (b : β₁), a.val ≠ τ b.val := fun a b h => by
    have h1 : τ b.val = a.val := h.symm
    have h2 : b.val = a.val := by rw [← hτ b.val, h1, a.property]
    have hb := b.property
    rw [h1, h2] at hb
    exact lt_irrefl _ hb
  have h12 : ∀ (a b : β₁), a.val ≠ τ b.val := fun a b h => by
    have ha := a.property
    rw [h, hτ b.val] at ha
    exact lt_asymm b.property ha
  have hcheck : ∀ x y : β₀ ⊕ (β₁ ⊕ β₁), ∀ k l : lam,
      (Matrix.fromBlocks (1 : Matrix β₀ β₀ (Matrix lam lam F2)) 0 0
        (Matrix.fromBlocks (diagonal fun _ => 1 + E) D_E D_E (diagonal fun _ => 1 + E))) x y k l =
      permMat (singleLaneEquiv l₀ τ) (ePart x) (ePart y) k l := by
    intro x y k l
    rw [permMat_apply]
    rcases x with a | (a | a) <;> rcases y with b | (b | b)
    · -- both fixed
      simp only [fromBlocks_apply₁₁, Matrix.one_apply, ePart, Equiv.coe_fn_mk, singleLaneEquiv,
        a.property, ite_self, Prod.mk.injEq]
      by_cases hab : a = b
      · subst hab; simp [Matrix.one_apply]
      · have hab' : a.val ≠ b.val := fun h => hab (Subtype.ext h)
        simp [hab, hab']
    · -- fixed vs left
      have hab : a.val ≠ b.val := h01 a b
      simp [ePart, singleLaneEquiv, a.property, hab]
    · -- fixed vs right
      have hab : a.val ≠ τ b.val := h02 a b
      simp [ePart, singleLaneEquiv, a.property, hab]
    · -- left vs fixed
      have hab : a.val ≠ b.val := (h01 b a).symm
      have hτab : τ a.val ≠ b.val := (h02 b a).symm
      simp only [fromBlocks_apply₂₁, Matrix.zero_apply, ePart, Equiv.coe_fn_mk, singleLaneEquiv,
        Prod.mk.injEq]
      by_cases hk : k = l₀ <;> simp [hk, hab, hτab]
    · -- left vs left
      have hτne : τ a.val ≠ b.val := (h12 b a).symm
      simp only [fromBlocks_apply₂₂, fromBlocks_apply₁₁, diagonal_apply, ePart, Equiv.coe_fn_mk,
        singleLaneEquiv, Prod.mk.injEq]
      by_cases hab : a = b
      · subst hab
        rw [ite_eq_left rfl, h1E_apply]
        by_cases hk : k = l₀ <;> simp [hk, hτne]
      · have hab' : a.val ≠ b.val := fun h => hab (Subtype.ext h)
        rw [ite_eq_right hab, Matrix.zero_apply]
        by_cases hk : k = l₀ <;> simp [hk, hab', hτne]
    · -- left vs right
      have hab' : a.val ≠ τ b.val := h12 a b
      simp only [fromBlocks_apply₂₂, fromBlocks_apply₁₂, D_E, diagonal_apply, ePart,
        Equiv.coe_fn_mk, singleLaneEquiv, Prod.mk.injEq]
      by_cases hab : a = b
      · subst hab
        rw [ite_eq_left rfl]
        change (if k = l₀ ∧ l = l₀ then (1 : F2) else 0) = _
        by_cases hk : k = l₀ <;> simp [hk, hab', eq_comm]
      · have hτne : τ a.val ≠ τ b.val := fun h => hab (Subtype.ext (τ.injective h))
        rw [ite_eq_right hab, Matrix.zero_apply]
        by_cases hk : k = l₀ <;> simp [hk, hab', hτne]
    · -- right vs fixed
      have hab : τ a.val ≠ b.val := (h02 b a).symm
      have hτab : a.val ≠ b.val := (h01 b a).symm
      simp only [fromBlocks_apply₂₁, Matrix.zero_apply, ePart, Equiv.coe_fn_mk, singleLaneEquiv,
        Prod.mk.injEq, hτ a.val]
      by_cases hk : k = l₀ <;> simp [hk, hab, hτab]
    · -- right vs left
      have hτne : τ a.val ≠ b.val := (h12 b a).symm
      simp only [fromBlocks_apply₂₂, fromBlocks_apply₂₁, D_E, diagonal_apply, ePart,
        Equiv.coe_fn_mk, singleLaneEquiv, Prod.mk.injEq, hτ a.val]
      by_cases hab : a = b
      · subst hab
        rw [ite_eq_left rfl]
        change (if k = l₀ ∧ l = l₀ then (1 : F2) else 0) = _
        by_cases hk : k = l₀ <;> simp [hk, hτne, eq_comm]
      · have hab' : a.val ≠ b.val := fun h => hab (Subtype.ext h)
        rw [ite_eq_right hab, Matrix.zero_apply]
        by_cases hk : k = l₀ <;> simp [hk, hab', hτne]
    · -- right vs right
      have hne : a.val ≠ τ b.val := h12 a b
      simp only [fromBlocks_apply₂₂, fromBlocks_apply₂₂, diagonal_apply, ePart, Equiv.coe_fn_mk,
        singleLaneEquiv, Prod.mk.injEq, hτ a.val]
      by_cases hab : a = b
      · subst hab
        rw [ite_eq_left rfl, h1E_apply]
        by_cases hk : k = l₀ <;> simp [hk, hne]
      · have hτne : τ a.val ≠ τ b.val := fun h => hab (Subtype.ext (τ.injective h))
        rw [ite_eq_right hab, Matrix.zero_apply]
        by_cases hk : k = l₀ <;> simp [hk, hne, hτne]
  ext i j k l
  rw [reindex_apply, submatrix_apply, hcheck, ePart.apply_symm_apply, ePart.apply_symm_apply]

/-- **Depth `8` for any single-lane block permutation** on any finite set of blocks `β`. -/
theorem achievable_eight_singleLane (l₀ : lam) (π : Equiv.Perm β) :
    Achievable 8 (permMat (singleLaneEquiv l₀ π)) := by
  obtain ⟨τ₁, τ₂, h₁, h₂, rfl⟩ := exists_involution_mul_involution π
  rw [← singleLaneEquiv_mul, permMat_trans]
  exact (achievable_four_singleLaneInvolution l₀ h₂).mul
    (achievable_four_singleLaneInvolution l₀ h₁)

omit [Fintype lam] [DecidableEq lam] [Fintype β] [DecidableEq β] in
/-- **König / Birkhoff lane-routing decomposition**: every permutation `σ : Equiv.Perm (β × lam)`
factors as `R.trans (M.trans L)` where `R` and `L` are in-block lane permutations and
`M (b, l) = (π l b, l)` permutes blocks independently on each lane `l : lam`. -/
theorem exists_lane_routing [Finite lam] [Finite β] (σ : Equiv.Perm (β × lam)) :
    ∃ (rPerm lPerm : β → Equiv.Perm lam) (π : lam → Equiv.Perm β),
      ∀ b l, σ (b, l) = (π (rPerm b l) b, lPerm (π (rPerm b l) b) (rPerm b l)) := by
  classical
  have := Fintype.ofFinite lam
  have := Fintype.ofFinite β
  let k := Fintype.card lam
  let leftE : β × lam → β := fun e => e.1
  let rightE : β × lam → β := fun e => (σ e).1
  have hdegL : ∀ b : β, #((univ : Finset (β × lam)).filter (leftE · = b)) = k := fun b => by
    have hset : (univ : Finset (β × lam)).filter (leftE · = b) =
        univ.image (fun l : lam => (b, l)) := by
      ext ⟨b', l'⟩
      simp [leftE, eq_comm]
    rw [hset, card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), card_univ]
  have hdegR : ∀ b' : β, #((univ : Finset (β × lam)).filter (rightE · = b')) = k := fun b' => by
    have hset : (univ : Finset (β × lam)).filter (rightE · = b') =
        univ.image (fun l' : lam => σ.symm (b', l')) := by
      ext e
      simp only [mem_filter, mem_univ, true_and, mem_image, rightE]
      constructor
      · intro h
        refine ⟨(σ e).2, ?_⟩
        rw [← h]; exact σ.symm_apply_apply e
      · rintro ⟨l', rfl⟩
        simp
    rw [hset, card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (σ.symm.injective h)).2),
      card_univ]
  obtain ⟨col, hlt, hprop⟩ :=
    BipartiteEdgeColoring.exists_proper_of_regular leftE rightE k univ hdegL hdegR
  let eLam : Fin k ≃ lam := (Fintype.equivFin lam).symm
  let c : β × lam → lam := fun e => eLam ⟨col e, hlt e (mem_univ e)⟩
  have hr_inj : ∀ b : β, Function.Injective (fun l : lam => c (b, l)) := fun b l₁ l₂ h => by
    by_contra hne
    have hcol : col (b, l₁) = col (b, l₂) := by
      have := congrArg Fin.val (eLam.injective h)
      simpa using this
    exact hprop (b, l₁) (mem_univ _) (b, l₂) (mem_univ _)
      (fun he => hne (Prod.mk.inj he).2) (Or.inl rfl) hcol
  let rPerm : β → Equiv.Perm lam := fun b =>
    Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2 ⟨hr_inj b, rfl⟩)
  have hl_inj : ∀ b' : β, Function.Injective (fun l' : lam => c (σ.symm (b', l'))) :=
    fun b' l₁ l₂ h => by
      by_contra hne
      have hcol : col (σ.symm (b', l₁)) = col (σ.symm (b', l₂)) := by
        have := congrArg Fin.val (eLam.injective h)
        simpa using this
      exact hprop (σ.symm (b', l₁)) (mem_univ _) (σ.symm (b', l₂)) (mem_univ _)
        (fun he => hne (Prod.mk.inj (σ.symm.injective he)).2)
        (Or.inr (by simp [rightE])) hcol
  let lPermInv : β → Equiv.Perm lam := fun b' =>
    Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2 ⟨hl_inj b', rfl⟩)
  let lPerm : β → Equiv.Perm lam := fun b' => (lPermInv b').symm
  have hπ_inj : ∀ l : lam, Function.Injective (fun b : β => (σ (b, (rPerm b).symm l)).1) := by
    intro l b₁ b₂ h
    let e₁ : β × lam := (b₁, (rPerm b₁).symm l)
    let e₂ : β × lam := (b₂, (rPerm b₂).symm l)
    have hc₁ : c e₁ = l := (rPerm b₁).apply_symm_apply l
    have hc₂ : c e₂ = l := (rPerm b₂).apply_symm_apply l
    have hcol : col e₁ = col e₂ := by
      have := congrArg Fin.val (eLam.injective (hc₁.trans hc₂.symm))
      simpa using this
    by_contra hne
    exact hprop e₁ (mem_univ _) e₂ (mem_univ _)
      (fun he => hne (congrArg Prod.fst he)) (Or.inr h) hcol
  let π : lam → Equiv.Perm β := fun l =>
    Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2 ⟨hπ_inj l, rfl⟩)
  refine ⟨rPerm, lPerm, π, fun b l => ?_⟩
  have h1 : π (rPerm b l) b = (σ (b, l)).1 := by
    change (σ (b, (rPerm b).symm (rPerm b l))).1 = (σ (b, l)).1
    rw [(rPerm b).symm_apply_apply]
  have h2 : lPermInv (σ (b, l)).1 (σ (b, l)).2 = rPerm b l := by
    change c (σ.symm ((σ (b, l)).1, (σ (b, l)).2)) = c (b, l)
    rw [Prod.mk.eta, σ.symm_apply_apply]
  refine Prod.ext h1.symm ?_
  rw [h1]
  have h3 := congrArg (lPerm (σ (b, l)).1) h2
  change (lPermInv (σ (b, l)).1).symm (lPermInv (σ (b, l)).1 (σ (b, l)).2) = _ at h3
  rw [(lPermInv (σ (b, l)).1).symm_apply_apply] at h3
  exact h3

/-- Compose single-lane block permutations over the first `m` lanes of `eLam`. -/
private def laneProdUpTo (eLam : Fin (Fintype.card lam) ≃ lam) (π : lam → Equiv.Perm β) :
    (m : ℕ) → m ≤ Fintype.card lam → Equiv.Perm (β × lam)
  | 0, _ => 1
  | m + 1, hm =>
    (laneProdUpTo eLam π m (by omega)).trans (singleLaneEquiv (eLam ⟨m, hm⟩) (π (eLam ⟨m, hm⟩)))

/-- **Constant-in-block-count depth for arbitrary logical permutations** (arXiv:2601.20927,
Remark `remark:phantom_css_interblock_cnot_circuits`, sharpened from `8k + 8` to `8k`): every
logical permutation `P` on `β` blocks of `k = Fintype.card lam` logical qubits each is achievable
in depth at most `8 * Fintype.card lam`, independent of the number of blocks `Fintype.card β`. -/
theorem achievable_of_isLogicalPerm {P : Matrix β β (Matrix lam lam F2)} (hP : IsLogicalPerm P) :
    Achievable (8 * Fintype.card lam) P := by
  classical
  obtain ⟨σ, hσ⟩ := hP
  have hPeq : P = permMat σ := (comp β β lam lam F2).injective (hσ.trans (comp_permMat σ).symm)
  rw [hPeq]
  obtain ⟨rPerm, lPerm, π, hroute⟩ := exists_lane_routing σ
  let M : Equiv.Perm (β × lam) :=
    { toFun := fun p => (π p.2 p.1, p.2)
      invFun := fun p => ((π p.2).symm p.1, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have hσ_eq : σ = (inBlockEquiv rPerm).trans (M.trans (inBlockEquiv lPerm)) := by
    ext ⟨b, l⟩
    · exact congrArg Prod.fst (hroute b l)
    · exact congrArg Prod.snd (hroute b l)
  rw [hσ_eq, permMat_trans, permMat_trans]
  have hR : Achievable 0 (permMat (inBlockEquiv rPerm)) :=
    achievable_zero_of_isInBlock (isInBlock_permMat_inBlockEquiv rPerm)
  have hL : Achievable 0 (permMat (inBlockEquiv lPerm)) :=
    achievable_zero_of_isInBlock (isInBlock_permMat_inBlockEquiv lPerm)
  -- Express `M` as the composition of `singleLaneEquiv l (π l)` over all `l : lam`.
  have hM : Achievable (8 * Fintype.card lam) (permMat M) := by
    let eLam : Fin (Fintype.card lam) ≃ lam := (Fintype.equivFin lam).symm
    have hprod_ach : ∀ (m : ℕ) (hm : m ≤ Fintype.card lam),
        Achievable (8 * m) (permMat (laneProdUpTo eLam π m hm)) := by
      intro m
      induction m with
      | zero =>
        intro _
        simp only [laneProdUpTo, permMat_one, Nat.mul_zero]
        exact achievable_zero_of_isInBlock isInBlock_one
      | succ m ih =>
        intro hm
        rw [laneProdUpTo, permMat_trans]
        have := (ih (by omega)).mul
          (achievable_eight_singleLane (eLam ⟨m, hm⟩) (π (eLam ⟨m, hm⟩)))
        rwa [show 8 * m + 8 = 8 * (m + 1) by ring] at this
    have hprod_apply : ∀ (m : ℕ) (hm : m ≤ Fintype.card lam) (b : β) (l : lam),
        laneProdUpTo eLam π m hm (b, l) =
          (if (eLam.symm l).val < m then π l b else b, l) := by
      intro m
      induction m with
      | zero => intro _ b l; simp [laneProdUpTo]
      | succ m ih =>
        intro hm b l
        change singleLaneEquiv (eLam ⟨m, hm⟩) (π (eLam ⟨m, hm⟩))
          (laneProdUpTo eLam π m (by omega) (b, l)) = _
        rw [ih (by omega) b l]
        simp only [singleLaneEquiv, Equiv.coe_fn_mk]
        by_cases hlt : (eLam.symm l).val < m
        · have hne : l ≠ eLam ⟨m, hm⟩ := fun h => by
            have := congrArg (fun x => (eLam.symm x).val) h
            simp at this; omega
          simp [hlt, hne, show (eLam.symm l).val < m + 1 by omega]
        · by_cases heq : l = eLam ⟨m, hm⟩
          · subst heq
            simp
          · have hne_val : (eLam.symm l).val ≠ m := fun h => heq (by
              have : eLam.symm l = ⟨m, hm⟩ := Fin.ext h
              rw [← this, eLam.apply_symm_apply])
            have hnot : ¬ (eLam.symm l).val < m + 1 := by omega
            simp [hlt, heq, hnot]
    have hMeq : laneProdUpTo eLam π (Fintype.card lam) le_rfl = M := by
      ext ⟨b, l⟩
      · simp [hprod_apply, M, (eLam.symm l).isLt]
      · simp [hprod_apply, M]
    rw [← hMeq]
    exact hprod_ach (Fintype.card lam) le_rfl
  have htot := hR.mul (hM.mul hL)
  simpa using htot

end PermMatrix

section FullSynthesis

/-- **Arbitrary `CNOT` circuits on `2^a` phantom codeblocks with no residual permutation**
(arXiv:2601.20927, Thm. `thm:phantom_css_interblock_cnot_circuits` combined with
Remark `remark:phantom_css_interblock_cnot_circuits`, sharpened from `+ 8k + 8` to `+ 8k`):
every invertible logical `CNOT` circuit `X` on `2^a` blocks of `k = Fintype.card lam` logical
qubits each is achievable in depth at most `4 (2^a - 1) + 8k`, with no residual permutation of the
logical qubits. -/
theorem achievable_of_isUnit (a : ℕ)
    {X : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) (Matrix lam lam F2)} (hX : IsUnit X) :
    Achievable (4 * (2 ^ a - 1) + 8 * Fintype.card lam) X := by
  obtain ⟨P, Y, hP, hY, rfl⟩ := exists_isLogicalPerm_mul_achievable a X hX
  have h := (achievable_of_isLogicalPerm hP).mul hY
  rwa [add_comm] at h

end FullSynthesis

end MultiBlock

end CSSCode
