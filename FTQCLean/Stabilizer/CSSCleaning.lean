/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CSS

/-!
# Cleaning for CSS codes: `X`- and `Z`-type logical operators

For a CSS code with stabilizer codes `C_X`, `C_Z`, the `X`-type logical operators are
`C_Z^⊥ / C_X` and the `Z`-type ones `C_X^⊥ / C_Z`, each of dimension `k`. For a region `A`, let
`xCount A` (`zCount A`) be the dimension of the `X`-type (`Z`-type) logical operators supported on
`A`, modulo the `X`-type (`Z`-type) stabilizers supported on `A`.

**Theorem** (`CSSCode.xCount_add_zCount_compl`). For complementary regions,
`xCount A + zCount Aᶜ = k`.

Consequences: if no nontrivial `X`-type logical operator is supported on `A` (for example if `|A|`
is below the `X`-distance), every `Z`-type logical operator can be moved off `A` by a `Z`-type
stabilizer (`CSSCode.exists_z_clean`, `CSSCode.exists_z_clean_of_card_lt`), and symmetrically.

The classical linear algebra (`LinearCode.finrank_dual_inf_supp_add`): for a code `C` of length
`n`, `dim (C^⊥ ∩ F(A)) + dim C + |Aᶜ| = n + dim (C ∩ F(Aᶜ))`, `F(A)` the words supported on `A`;
`F(A)^⊥ = F(Aᶜ)` (`LinearCode.dual_supp`).

Source: B. Yoshida and I. Chuang, Phys. Rev. A 81, 052302 (2010), arXiv:1002.0085; the CSS form is
used throughout the analysis of CSS codes, e.g. S. Bravyi, D. Poulin and B. Terhal,
Phys. Rev. Lett. 104, 050503 (2010).
-/

open Module

namespace LinearCode

variable {K ι : Type*} [Field K] [Fintype ι]

/-- The words supported on `A`. -/
def supp (A : Set ι) : LinearCode K ι where
  carrier := {x | ∀ i ∉ A, x i = 0}
  add_mem' hx hy i hi := by simp [hx i hi, hy i hi]
  zero_mem' _ _ := rfl
  smul_mem' c x hx i hi := by simp [hx i hi]

omit [Fintype ι] in
theorem mem_supp {A : Set ι} {x : ι → K} : x ∈ supp A ↔ ∀ i ∉ A, x i = 0 := Iff.rfl

omit [Fintype ι] in
/-- The words supported on the finite set `A` form an `|A|`-dimensional space. -/
theorem finrank_supp (A : Finset ι) :
    finrank K (supp (K := K) (A : Set ι)) = A.card := by
  classical
  let e : supp (K := K) (A : Set ι) ≃ₗ[K] ({i // i ∈ A} → K) :=
    { toFun := fun x i => x.val i.val
      invFun := fun y => ⟨fun i => if h : i ∈ A then y ⟨i, h⟩ else 0, fun i hi => by
        have : i ∉ A := hi
        simp [this]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun x => by
        apply Subtype.ext
        funext i
        by_cases hi : i ∈ A
        · simp [hi]
        · simp [hi, x.property i hi]
      right_inv := fun y => by
        funext i
        simp [i.property] }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

/-- The dual of the words supported on `A` is the words supported on `Aᶜ`. -/
theorem dual_supp (A : Set ι) : (supp (K := K) A).dual = supp Aᶜ := by
  classical
  refine le_antisymm (fun y hy i hi => ?_) (fun y hy => ?_)
  · have hiA : i ∈ A := by simpa using hi
    have hs : (Pi.single i 1 : ι → K) ∈ supp A := fun j hj => by
      have : j ≠ i := fun h => hj (h ▸ hiA)
      simp [this]
    have := mem_dual.mp hy _ hs
    simpa using this
  · rw [mem_dual]
    intro x hx
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i ∈ A
    · rw [hy i (by simpa using hi), mul_zero]
    · rw [hx i hi, zero_mul]

/-- The dual of an intersection is the sum of the duals. -/
theorem dual_inf (C D : LinearCode K ι) : (C ⊓ D).dual = C.dual ⊔ D.dual :=
  LinearMap.BilinForm.orthogonal_inf_of_nondegenerate wordForm_mul_nondegenerate
    wordForm_mul_isRefl

/-- `dim (C^⊥ ∩ F(A)) + dim C + |Aᶜ| = n + dim (C ∩ F(Aᶜ))`. -/
theorem finrank_dual_inf_supp_add [DecidableEq ι] (C : LinearCode K ι) (A : Finset ι) :
    finrank K (C.dual ⊓ supp (A : Set ι) : LinearCode K ι) + finrank K C + Aᶜ.card =
      Fintype.card ι + finrank K (C ⊓ supp ((Aᶜ : Finset ι) : Set ι) : LinearCode K ι) := by
  have h1 := finrank_dual_add_finrank (C.dual ⊓ supp (A : Set ι) : LinearCode K ι)
  rw [dual_inf, dual_dual, dual_supp, ← Finset.coe_compl] at h1
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq C
    (supp ((Aᶜ : Finset ι) : Set ι) : LinearCode K ι)
  rw [finrank_supp] at h2
  omega

/-- **Classical cleaning.** Let `H ≤ W^⊥`. If every word of `H^⊥` supported on `A` lies in `W`,
every word of `W^⊥` is, up to `H`, supported on `Aᶜ`. -/
theorem exists_clean [DecidableEq ι] {W H : LinearCode K ι} (hHW : H ≤ W.dual) {A : Finset ι}
    (hA : H.dual ⊓ supp (A : Set ι) ≤ W) {v : ι → K} (hv : v ∈ W.dual) :
    ∃ u ∈ H, v + u ∈ supp ((Aᶜ : Finset ι) : Set ι) := by
  have hle : (W.dual ⊓ supp ((Aᶜ : Finset ι) : Set ι)) ⊔ H ≤ W.dual := sup_le inf_le_left hHW
  have hdim : finrank K W.dual ≤
      finrank K ((W.dual ⊓ supp ((Aᶜ : Finset ι) : Set ι)) ⊔ H : LinearCode K ι) := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq
      (W.dual ⊓ supp ((Aᶜ : Finset ι) : Set ι)) H
    have h2 : (W.dual ⊓ supp ((Aᶜ : Finset ι) : Set ι)) ⊓ H =
        H ⊓ supp ((Aᶜ : Finset ι) : Set ι) := by
      rw [inf_comm, ← inf_assoc, inf_eq_left.mpr hHW]
    rw [h2] at h1
    have e1 := finrank_dual_inf_supp_add W Aᶜ
    rw [compl_compl] at e1
    have e2 := finrank_dual_inf_supp_add H A
    have e3 : finrank K (H.dual ⊓ supp (A : Set ι) : LinearCode K ι) ≤
        finrank K (W ⊓ supp (A : Set ι) : LinearCode K ι) :=
      Submodule.finrank_mono (le_inf hA inf_le_right)
    have e4 := finrank_dual_add_finrank W
    have e5 := finrank_dual_add_finrank H
    have e6 : A.card + Aᶜ.card = Fintype.card ι := Finset.card_add_card_compl A
    omega
  have hWN := Submodule.eq_of_le_of_finrank_le hle hdim
  rw [← hWN] at hv
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hv
  refine ⟨-z, neg_mem hz, ?_⟩
  rw [add_neg_cancel_right]
  exact hy.2

end LinearCode

/-- For `U ≤ V`, the count `dim (V ∩ A) - dim (U ∩ A)` vanishes exactly when `V ∩ A ≤ U`. -/
theorem Submodule.finrank_inf_sub_finrank_inf_eq_zero_iff {K M : Type*} [Field K]
    [AddCommGroup M] [Module K M] [FiniteDimensional K M] {U V : Submodule K M} (h : U ≤ V)
    (A : Submodule K M) :
    Module.finrank K (V ⊓ A : Submodule K M) - Module.finrank K (U ⊓ A : Submodule K M) = 0 ↔
      V ⊓ A ≤ U := by
  rw [Nat.sub_eq_zero_iff_le]
  constructor
  · intro h'
    rw [← Submodule.eq_of_le_of_finrank_le (inf_le_inf_right A h) h']
    exact inf_le_left
  · exact fun h' => Submodule.finrank_mono fun v hv => ⟨h' hv, hv.2⟩

namespace CSSCode

open LinearCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (C : CSSCode ι)

/-- The `X`-type logical operators supported on `A`, modulo the `X`-type stabilizers on `A`. -/
noncomputable def xCount (A : Finset ι) : ℕ :=
  finrank F2 (C.C_Z.dual ⊓ supp (A : Set ι) : LinearCode F2 ι) -
    finrank F2 (C.C_X ⊓ supp (A : Set ι) : LinearCode F2 ι)

/-- The `Z`-type logical operators supported on `A`, modulo the `Z`-type stabilizers on `A`. -/
noncomputable def zCount (A : Finset ι) : ℕ :=
  finrank F2 (C.C_X.dual ⊓ supp (A : Set ι) : LinearCode F2 ι) -
    finrank F2 (C.C_Z ⊓ supp (A : Set ι) : LinearCode F2 ι)

/-- **CSS cleaning identity.** The `X`-type logical operators supported on a region and the `Z`-type
logical operators supported on its complement together number `k`. -/
theorem xCount_add_zCount_compl (A : Finset ι) :
    C.xCount A + C.zCount Aᶜ = C.toStabCode.numLogical := by
  have e1 := finrank_dual_inf_supp_add C.C_Z A
  have e2 := finrank_dual_inf_supp_add C.C_X Aᶜ
  rw [compl_compl] at e2
  have m1 := Submodule.finrank_mono (inf_le_inf_right (supp (K := F2) (A : Set ι)) C.orth)
  have m2 := Submodule.finrank_mono
    (inf_le_inf_right (supp (K := F2) ((Aᶜ : Finset ι) : Set ι)) C.C_Z_le_C_X_dual)
  have hk := C.numLogical_toStabCode_add
  have hc : A.card + Aᶜ.card = Fintype.card ι := Finset.card_add_card_compl A
  unfold xCount zCount
  omega

/-- By symmetry, `zCount A + xCount Aᶜ = k`. -/
theorem zCount_add_xCount_compl (A : Finset ι) :
    C.zCount A + C.xCount Aᶜ = C.toStabCode.numLogical := by
  have := C.xCount_add_zCount_compl Aᶜ
  rw [compl_compl] at this
  omega

omit [DecidableEq ι] in
/-- No nontrivial `X`-type logical operator is supported on `A` exactly when `xCount A = 0`. -/
theorem xCount_eq_zero_iff (A : Finset ι) :
    C.xCount A = 0 ↔ C.C_Z.dual ⊓ supp (A : Set ι) ≤ C.C_X :=
  Submodule.finrank_inf_sub_finrank_inf_eq_zero_iff C.orth _

omit [DecidableEq ι] in
/-- No nontrivial `Z`-type logical operator is supported on `A` exactly when `zCount A = 0`. -/
theorem zCount_eq_zero_iff (A : Finset ι) :
    C.zCount A = 0 ↔ C.C_X.dual ⊓ supp (A : Set ι) ≤ C.C_Z :=
  Submodule.finrank_inf_sub_finrank_inf_eq_zero_iff C.C_Z_le_C_X_dual _

/-- If no nontrivial `X`-type logical operator is supported on `A`, all `k` `Z`-type logical
operators are supported on `Aᶜ`. -/
theorem zCount_compl_of_xCount_eq_zero {A : Finset ι} (hA : C.xCount A = 0) :
    C.zCount Aᶜ = C.toStabCode.numLogical := by
  have := C.xCount_add_zCount_compl A
  omega

/-- If no nontrivial `Z`-type logical operator is supported on `A`, all `k` `X`-type logical
operators are supported on `Aᶜ`. -/
theorem xCount_compl_of_zCount_eq_zero {A : Finset ι} (hA : C.zCount A = 0) :
    C.xCount Aᶜ = C.toStabCode.numLogical := by
  have := C.zCount_add_xCount_compl A
  omega

/-- **Cleaning `Z`-type logical operators.** If no nontrivial `X`-type logical operator is supported
on `A`, every `Z`-type logical operator is equivalent, up to a `Z`-type stabilizer, to one supported
on `Aᶜ`. -/
theorem exists_z_clean {A : Finset ι} (hA : C.C_Z.dual ⊓ supp (A : Set ι) ≤ C.C_X)
    {z : ι → F2} (hz : z ∈ C.C_X.dual) :
    ∃ u ∈ C.C_Z, z + u ∈ supp ((Aᶜ : Finset ι) : Set ι) :=
  LinearCode.exists_clean C.C_Z_le_C_X_dual hA hz

/-- **Cleaning `X`-type logical operators.** If no nontrivial `Z`-type logical operator is supported
on `A`, every `X`-type logical operator is equivalent, up to an `X`-type stabilizer, to one
supported on `Aᶜ`. -/
theorem exists_x_clean {A : Finset ι} (hA : C.C_X.dual ⊓ supp (A : Set ι) ≤ C.C_Z)
    {x : ι → F2} (hx : x ∈ C.C_Z.dual) :
    ∃ u ∈ C.C_X, x + u ∈ supp ((Aᶜ : Finset ι) : Set ι) :=
  LinearCode.exists_clean C.orth hA hx

omit [DecidableEq ι] in
/-- A region of fewer qubits than the `X`-distance supports no nontrivial `X`-type logical
operator. -/
theorem dual_inf_supp_le_of_xDistGE {d : ℕ} (hd : C.XDistGE d) {A : Finset ι}
    (hA : A.card < d) : C.C_Z.dual ⊓ supp (A : Set ι) ≤ C.C_X := by
  classical
  intro x ⟨hx, hxA⟩
  refine hd x hx (lt_of_le_of_lt ?_ hA)
  rw [hammingNorm]
  refine Finset.card_le_card fun i hi => ?_
  rw [Finset.mem_filter] at hi
  by_contra h
  exact hi.2 (hxA i h)

omit [DecidableEq ι] in
/-- A region of fewer qubits than the `Z`-distance supports no nontrivial `Z`-type logical
operator. -/
theorem dual_inf_supp_le_of_zDistGE {d : ℕ} (hd : C.ZDistGE d) {A : Finset ι}
    (hA : A.card < d) : C.C_X.dual ⊓ supp (A : Set ι) ≤ C.C_Z := by
  classical
  intro z ⟨hz, hzA⟩
  refine hd z hz (lt_of_le_of_lt ?_ hA)
  rw [hammingNorm]
  refine Finset.card_le_card fun i hi => ?_
  rw [Finset.mem_filter] at hi
  by_contra h
  exact hi.2 (hzA i h)

/-- `Z`-type logical operators avoid any region of fewer qubits than the `X`-distance. -/
theorem exists_z_clean_of_card_lt {d : ℕ} (hd : C.XDistGE d) {A : Finset ι} (hA : A.card < d)
    {z : ι → F2} (hz : z ∈ C.C_X.dual) :
    ∃ u ∈ C.C_Z, z + u ∈ supp ((Aᶜ : Finset ι) : Set ι) :=
  C.exists_z_clean (C.dual_inf_supp_le_of_xDistGE hd hA) hz

/-- `X`-type logical operators avoid any region of fewer qubits than the `Z`-distance. -/
theorem exists_x_clean_of_card_lt {d : ℕ} (hd : C.ZDistGE d) {A : Finset ι} (hA : A.card < d)
    {x : ι → F2} (hx : x ∈ C.C_Z.dual) :
    ∃ u ∈ C.C_X, x + u ∈ supp ((Aᶜ : Finset ι) : Set ι) :=
  C.exists_x_clean (C.dual_inf_supp_le_of_zDistGE hd hA) hx

/-- **The CSS Singleton-type bound.** If a region `A` supports no nontrivial `X`-type logical
operator, its complement has at least `k` qubits; in particular `k ≤ n - d_X + 1`. -/
theorem numLogical_le_card_compl_of_xCount_eq_zero {A : Finset ι} (hA : C.xCount A = 0) :
    C.toStabCode.numLogical ≤ Aᶜ.card := by
  have h1 := C.zCount_compl_of_xCount_eq_zero hA
  have h2 := Submodule.finrank_mono
    (inf_le_right : C.C_X.dual ⊓ supp ((Aᶜ : Finset ι) : Set ι) ≤ supp ((Aᶜ : Finset ι) : Set ι))
  rw [finrank_supp] at h2
  unfold zCount at h1
  omega

end CSSCode
