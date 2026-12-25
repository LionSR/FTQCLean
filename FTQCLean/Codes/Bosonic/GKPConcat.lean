/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Bosonic.GKPSingleMode
import FTQCLean.Codes.Bosonic.GKPQudit

/-!
# Concatenating a single-mode GKP code with a stabilizer code

Let `B` be a GKP code on one mode with a prime number `p` of levels, stabilizer lattice
`L_B` and distance at least `δ`, and let `V ⊆ (ℤ/p)^{2n}` be a symplectic subspace, for instance
`V = S.hat` for a stabilizer code `S` on `n` qudits of dimension `p`. Encoding each of `n` modes
in `B` and the `n` resulting qudits in `S` gives a GKP code on `n` modes, whose stabilizer lattice
is

`Λ_B(V) = { y : y_j ∈ L_B^⊥ for every mode j, and the logical classes of the y_j form a vector
of V }`,

where the logical class of `y_j ∈ L_B^⊥` is built from its syndromes `s₁ = ω(g₁, y_j)` and
`s₂ = ω(g₂, y_j)` as `(s₂, -s₁)` mod `p` (compare `GKP.Code.logicalEquiv`). For the square base
code this is exactly Construction A (`GKP.concat_squareCode`, `FTQCLean.Codes.Bosonic.GKPQudit`);
for the hexagonal base code it is the hexagonal GKP code
concatenated with `S`. Concatenation of GKP codes with qubit codes is discussed in
arXiv:quant-ph/0008040v3 and arXiv:2109.14645v3; the general statements below, for any prime
number of levels and any symplectic subspace, are this library's.

We prove, for every symplectic subspace `V`:

* `Λ_B(V)` is symplectically integral when `V` is isotropic, and `Λ_B(V)^⊥ = Λ_B(V^⊥)`;
* `[Λ_B(W) : Λ_B(V)] = p^{dim W - dim V}` for `V ≤ W`, since `Λ_B(V)` is the preimage of `V` under
  the surjective class map;
* if every element of `V^⊥ \ V` has weight at least `d`, every vector of `Λ_B(V^⊥) \ Λ_B(V)` has
  length at least `√d δ`: a nontrivial logical vector acts nontrivially on at least `d` modes, and
  on each of them it is a nontrivial logical vector of `B`.

The key identity is `ω(y, y') Δ = ∑_j (s₁(y_j) s₂(y'_j) - s₂(y_j) s₁(y'_j))`
(`GKP.Code.form_mul_delta`), so `ω(y, y') ∈ ℤ` exactly when the symplectic form of the logical
class vectors vanishes mod `p`. With the hexagonal base code (`δ = 3^{-1/4}`) a stabilizer code of
distance `d` gives a GKP code of distance at least `√d · 3^{-1/4}`.

## Main definitions

* `GKP.comp j y`: the component of `y` on mode `j`.
* `GKP.classVec B p y`: the vector of logical classes of the components of `y`.
* `GKP.concat B p V`: the lattice `Λ_B(V)`.

## Main statements

* `GKP.symplecticDual_concat`: `Λ_B(V)^⊥ = Λ_B(V^⊥)`.
* `GKP.distGE_concat`: the distance bound `√d δ`.
* `GKP.concat_squareCode`: with the square base code, `Λ_B(V)` is Construction A.
* `GKP.relIndex_concat`: `[Λ_B(W) : Λ_B(V)] = p^{dim W - dim V}`, so a stabilizer code with `k`
  logical qudits gives `p^k` levels (`StabCode.relIndex_gkpConcat`,
  `QuditStabCode.relIndex_gkpConcat`).
* `StabCode.gkpConcat`, `QuditStabCode.gkpConcat`: the concatenation of a stabilizer code with a
  single-mode code.
* `StabCode.distGE_hexConcat`: a qubit stabilizer code of distance `d` concatenated with the
  hexagonal code has distance at least `√d · 3^{-1/4}`.
-/

open Module

namespace GKP

variable {ι : Type*}

/-! ### Modes -/

/-- The component of a phase-space vector on mode `j`. -/
def comp (j : ι) (y : Symp ι ℝ) : Symp Unit ℝ := mode (y (Sum.inl j)) (y (Sum.inr j))

/-- The phase-space vector with prescribed components on every mode. -/
def glue (z : ι → Symp Unit ℝ) : Symp ι ℝ :=
  Sum.elim (fun k => z k (Sum.inl ())) (fun k => z k (Sum.inr ()))

theorem comp_glue (z : ι → Symp Unit ℝ) (j : ι) : comp j (glue z) = z j := by
  rw [eq_mode (z j)]; rfl

theorem comp_add (j : ι) (x y : Symp ι ℝ) : comp j (x + y) = comp j x + comp j y := by
  funext k; rcases k with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> rfl

theorem comp_zsmul (j : ι) (c : ℤ) (y : Symp ι ℝ) : comp j (c • y) = c • comp j y := by
  funext k; rcases k with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> rfl

theorem comp_zero (j : ι) : comp j (0 : Symp ι ℝ) = 0 := by
  funext k; rcases k with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> rfl

variable [Fintype ι]

/-- The symplectic form is the sum of the forms of the components. -/
theorem form_eq_sum_comp (x y : Symp ι ℝ) :
    Symp.form x y = ∑ j, Symp.form (comp j x) (comp j y) := by
  simp only [comp, form_mode]
  simp only [Symp.form_apply, dotProduct, Symp.x_apply, Symp.z_apply, Finset.sum_sub_distrib]

/-- The squared length is the sum of the squared lengths of the components. -/
theorem pnorm_sq_eq_sum_comp (y : Symp ι ℝ) : pnorm y ^ 2 = ∑ j, pnorm (comp j y) ^ 2 := by
  rw [pnorm_sq, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  simp only [comp, pnorm_sq_mode]

/-! ### Logical classes -/

variable (B : Code Unit) (p : ℕ) [Fact p.Prime]

/-- The vector of logical classes of the components: with the syndromes `s₁ = ω(g₁, y_j)` and
`s₂ = ω(g₂, y_j)`, the class of `y_j` is `(s₂, -s₁)` mod `p`, as a symplectic vector over
`ZMod p`. With this sign convention a vector `u/√p` of the square code has class `u mod p`
(`GKP.concat_squareCode`). -/
noncomputable def classVec (y : Symp ι ℝ) : Symp ι (ZMod p) :=
  Sum.elim (fun j => ((B.syn (Sum.inr ()) (comp j y) : ℤ) : ZMod p))
    (fun j => ((-B.syn (Sum.inl ()) (comp j y) : ℤ) : ZMod p))

/-- The integer `∑_j (s₁(x_j) s₂(y_j) - s₂(x_j) s₁(y_j))`. -/
noncomputable def synForm (x y : Symp ι ℝ) : ℤ :=
  ∑ j, (B.syn (Sum.inl ()) (comp j x) * B.syn (Sum.inr ()) (comp j y) -
    B.syn (Sum.inr ()) (comp j x) * B.syn (Sum.inl ()) (comp j y))

variable {B p}

theorem form_mul_delta_eq {x y : Symp ι ℝ} (hx : ∀ j, comp j x ∈ symplecticDual B.carrier)
    (hy : ∀ j, comp j y ∈ symplecticDual B.carrier) :
    Symp.form x y * B.delta = synForm B x y := by
  rw [form_eq_sum_comp, Finset.sum_mul, synForm, Int.cast_sum]
  exact Finset.sum_congr rfl fun j _ => B.form_mul_delta (hx j) (hy j)

theorem form_classVec (x y : Symp ι ℝ) :
    Symp.form (classVec B p x) (classVec B p y) = -(synForm B x y : ZMod p) := by
  simp only [Symp.form_apply, dotProduct, Symp.x_apply, Symp.z_apply, classVec, synForm,
    Sum.elim_inl, Sum.elim_inr]
  push_cast
  rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Integrality from the logical classes**: `ω(x, y) ∈ ℤ` exactly when the symplectic form of
the class vectors vanishes mod `p`. -/
theorem exists_form_eq_iff (hB : B.numLevels = p) {x y : Symp ι ℝ}
    (hx : ∀ j, comp j x ∈ symplecticDual B.carrier)
    (hy : ∀ j, comp j y ∈ symplecticDual B.carrier) :
    (∃ k : ℤ, Symp.form x y = k) ↔ Symp.form (classVec B p x) (classVec B p y) = 0 := by
  have hΔ := B.delta_ne_zero
  have h := form_mul_delta_eq hx hy
  rw [form_classVec, neg_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd, ← hB,
    Code.numLevels_dvd_iff]
  rw [Code.delta_eq] at h hΔ
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [hk] at h
    have : ((synForm B x y : ℤ) : ℝ) = ((B.gramInt (Sum.inl ()) (Sum.inr ()) * k : ℤ) : ℝ) := by
      rw [← h]; push_cast; ring
    exact_mod_cast this
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [hm] at h
    push_cast at h
    exact mul_right_cancel₀ hΔ (h.trans (mul_comm _ _))

omit [Fintype ι] in
theorem classVec_add {x y : Symp ι ℝ} (hx : ∀ j, comp j x ∈ symplecticDual B.carrier)
    (hy : ∀ j, comp j y ∈ symplecticDual B.carrier) :
    classVec B p (x + y) = classVec B p x + classVec B p y := by
  funext k
  rcases k with j | j
  · simp [classVec, comp_add, B.syn_add (hx j) (hy j)]
  · simp only [classVec, Sum.elim_inr, Pi.add_apply, comp_add, B.syn_add (hx j) (hy j)]
    push_cast
    ring

omit [Fintype ι] in
theorem classVec_zsmul {y : Symp ι ℝ} (hy : ∀ j, comp j y ∈ symplecticDual B.carrier) (c : ℤ) :
    classVec B p (c • y) = c • classVec B p y := by
  funext k
  rcases k with j | j <;> simp only [classVec, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply] <;>
    rw [comp_zsmul, B.syn_zsmul (hy j), zsmul_eq_mul] <;> push_cast <;> ring

omit [Fintype ι] in
theorem classVec_zero : classVec B p (0 : Symp ι ℝ) = 0 := by
  funext k
  rcases k with j | j <;> simp [classVec, comp_zero, Code.syn_zero]

/-! ### The concatenated lattice -/

variable (B p)

/-- The stabilizer lattice `Λ_B(V)` of the concatenation of the single-mode code `B` with the
symplectic subspace `V ⊆ (ℤ/p)^{2n}`. -/
noncomputable def concat (V : Submodule (ZMod p) (Symp ι (ZMod p))) : Submodule ℤ (Symp ι ℝ) where
  carrier := {y | (∀ j, comp j y ∈ symplecticDual B.carrier) ∧ classVec B p y ∈ V}
  add_mem' {x y} hx hy := ⟨fun j => by rw [comp_add]; exact add_mem (hx.1 j) (hy.1 j),
    by rw [classVec_add hx.1 hy.1]; exact V.add_mem hx.2 hy.2⟩
  zero_mem' := ⟨fun j => by rw [comp_zero]; exact zero_mem _,
    by rw [classVec_zero]; exact V.zero_mem⟩
  smul_mem' c y hy := ⟨fun j => by rw [comp_zsmul]; exact zsmul_mem (hy.1 j) c,
    by rw [classVec_zsmul hy.1]; exact V.toAddSubgroup.zsmul_mem hy.2 c⟩

variable {B p}

omit [Fintype ι] in
theorem mem_concat {V : Submodule (ZMod p) (Symp ι (ZMod p))} {y : Symp ι ℝ} :
    y ∈ concat B p V ↔ (∀ j, comp j y ∈ symplecticDual B.carrier) ∧ classVec B p y ∈ V :=
  Iff.rfl

/-- For an isotropic subspace `V` the lattice `Λ_B(V)` is symplectically integral. -/
theorem concat_isIntegral (hB : B.numLevels = p) {V : Submodule (ZMod p) (Symp ι (ZMod p))}
    (hV : Symp.IsIsotropic V) {x y : Symp ι ℝ} (hx : x ∈ concat B p V) (hy : y ∈ concat B p V) :
    ∃ k : ℤ, Symp.form x y = k :=
  (exists_form_eq_iff hB hx.1 hy.1).2 (Symp.isIsotropic_iff.1 hV _ hx.2 _ hy.2)

/-- The syndromes of a vector of the base stabilizer lattice vanish mod `p`. -/
theorem syn_cast_eq_zero (hB : B.numLevels = p) {w : Symp Unit ℝ} (hw : w ∈ B.carrier)
    (i : Unit ⊕ Unit) : (B.syn i w : ZMod p) = 0 := by
  have h := (B.mem_carrier_iff_dvd (B.le_symplecticDual hw)).1 hw
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ← hB]
  rcases i with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
  exacts [h.1, h.2]

omit [Fintype ι] in
/-- A vector of the base stabilizer lattice placed on one mode lies in `Λ_B(V)`. -/
theorem glue_single_mem_concat [DecidableEq ι] (hB : B.numLevels = p)
    (V : Submodule (ZMod p) (Symp ι (ZMod p)))
    (j : ι) {w : Symp Unit ℝ} (hw : w ∈ B.carrier) : glue (Pi.single j w) ∈ concat B p V := by
  have hcomp : ∀ k, comp k (glue (Pi.single j w)) ∈ symplecticDual B.carrier := by
    intro k
    rw [comp_glue]
    by_cases hk : k = j
    · subst hk; rw [Pi.single_eq_same]; exact B.le_symplecticDual hw
    · rw [Pi.single_eq_of_ne hk]; exact zero_mem _
  refine ⟨hcomp, ?_⟩
  have : classVec B p (glue (Pi.single j w)) = 0 := by
    funext k
    rcases k with k | k <;> simp only [classVec, Sum.elim_inl, Sum.elim_inr, comp_glue,
      Pi.zero_apply, Int.cast_neg, neg_eq_zero] <;>
      by_cases hk : k = j
    all_goals first
      | (subst hk; rw [Pi.single_eq_same]; exact syn_cast_eq_zero hB hw _)
      | (rw [Pi.single_eq_of_ne hk, Code.syn_zero, Int.cast_zero])
  rw [this]
  exact V.zero_mem

/-- **Duality.** `Λ_B(V)^⊥ = Λ_B(V^⊥)` for every subspace `V`. -/
theorem symplecticDual_concat (hB : B.numLevels = p) (V : Submodule (ZMod p) (Symp ι (ZMod p))) :
    symplecticDual (concat B p V) = concat B p (Symp.dual V) := by
  classical
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  apply le_antisymm
  · intro y hy
    -- the components of `y` are in `L_B^⊥`, from the base lattice on single modes
    have hcomp : ∀ j, comp j y ∈ symplecticDual B.carrier := by
      intro j w hw
      obtain ⟨k, hk⟩ := hy _ (glue_single_mem_concat hB V j hw)
      refine ⟨k, ?_⟩
      rw [form_eq_sum_comp, Finset.sum_eq_single j] at hk
      · rwa [comp_glue, Pi.single_eq_same] at hk
      · intro i _ hi
        rw [comp_glue, Pi.single_eq_of_ne hi, map_zero, LinearMap.zero_apply]
      · simp
    refine ⟨hcomp, Symp.mem_dual.2 fun v hv => ?_⟩
    -- lift `v` to a vector of `Λ_B(V)` with class vector `v`
    choose z hz hz1 hz2 using fun j => B.exists_syn_eq (-((v (Sum.inr j)).val : ℤ))
      ((v (Sum.inl j)).val : ℤ)
    have hcv : classVec B p (glue z) = v := by
      funext k
      rcases k with j | j <;> simp [classVec, comp_glue, hz1, hz2]
    have hx : glue z ∈ concat B p V := ⟨fun j => by rw [comp_glue]; exact hz j, hcv ▸ hv⟩
    have := (exists_form_eq_iff hB hx.1 hcomp).1 (hy _ hx)
    rwa [hcv] at this
  · intro y hy x hx
    exact (exists_form_eq_iff hB hx.1 hy.1).2 ((Symp.mem_dual.1 hy.2) _ hx.2)

/-- **Distance.** If every element of `W \ V` has weight at least `d` and the base code has
distance at least `δ ≥ 0`, every vector of `Λ_B(W) \ Λ_B(V)` has length at least `√d δ`. -/
theorem distGE_concat (hB : B.numLevels = p) {V W : Submodule (ZMod p) (Symp ι (ZMod p))}
    {d : ℕ} (hd : ∀ w ∈ W, w ∉ V → d ≤ Symp.weight w) {δ : ℝ} (hδ : 0 ≤ δ) (hBδ : B.DistGE δ)
    {y : Symp ι ℝ} (hyW : y ∈ concat B p W) (hyV : y ∉ concat B p V) :
    Real.sqrt d * δ ≤ pnorm y := by
  classical
  have hcV : classVec B p y ∉ V := fun h => hyV ⟨hyW.1, h⟩
  have hw : (d : ℝ) ≤ Symp.weight (classVec B p y) := by exact_mod_cast hd _ hyW.2 hcV
  -- on every mode of the support the component is a nontrivial logical vector of `B`
  have hsite : ∀ j ∈ Symp.support (classVec B p y), δ ^ 2 ≤ pnorm (comp j y) ^ 2 := by
    intro j hj
    have hnot : comp j y ∉ B.carrier := by
      intro hL
      rw [Symp.mem_support] at hj
      simp only [classVec, Sum.elim_inl, Sum.elim_inr, Int.cast_neg, ne_eq, neg_eq_zero] at hj
      rcases hj with h | h
      · exact h (syn_cast_eq_zero hB hL _)
      · exact h (syn_cast_eq_zero hB hL _)
    exact pow_le_pow_left₀ hδ (hBδ _ (hyW.1 j) hnot) 2
  have hsum : (Symp.weight (classVec B p y) : ℝ) * δ ^ 2 ≤ pnorm y ^ 2 := by
    rw [pnorm_sq_eq_sum_comp]
    calc (Symp.weight (classVec B p y) : ℝ) * δ ^ 2
        = ∑ j ∈ Symp.support (classVec B p y), δ ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]; rfl
      _ ≤ ∑ j ∈ Symp.support (classVec B p y), pnorm (comp j y) ^ 2 :=
          Finset.sum_le_sum hsite
      _ ≤ ∑ j, pnorm (comp j y) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun j _ _ => sq_nonneg _)
  have hfin : (d : ℝ) * δ ^ 2 ≤ pnorm y ^ 2 :=
    (mul_le_mul_of_nonneg_right hw (sq_nonneg δ)).trans hsum
  rw [show Real.sqrt d * δ = Real.sqrt (d * δ ^ 2) by
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hδ], ← Real.sqrt_sq (pnorm_nonneg y)]
  exact Real.sqrt_le_sqrt hfin

/-! ### Index -/

variable (B p) in
/-- The vectors all of whose components lie in `L_B^⊥`, as an additive subgroup. -/
noncomputable def compDual : AddSubgroup (Symp ι ℝ) := (concat B p ⊤).toAddSubgroup

variable (B p) in
/-- The class vector, as an additive map on `compDual B p`. -/
noncomputable def classHom : compDual (ι := ι) B p →+ Symp ι (ZMod p) where
  toFun y := classVec B p y.val
  map_zero' := classVec_zero
  map_add' x y := classVec_add x.property.1 y.property.1

omit [Fintype ι] in
theorem classHom_surjective : Function.Surjective (classHom (ι := ι) B p) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  intro v
  choose z hz hz1 hz2 using fun j => B.exists_syn_eq (-((v (Sum.inr j)).val : ℤ))
    ((v (Sum.inl j)).val : ℤ)
  refine ⟨⟨glue z, fun j => by rw [comp_glue]; exact hz j, Submodule.mem_top⟩, ?_⟩
  funext k
  rcases k with j | j <;> simp [classHom, classVec, comp_glue, hz1, hz2]

omit [Fintype ι] in
theorem toAddSubgroup_concat (V : Submodule (ZMod p) (Symp ι (ZMod p))) :
    (concat B p V).toAddSubgroup =
      (V.toAddSubgroup.comap (classHom B p)).map (compDual B p).subtype := by
  ext y
  simp only [Submodule.mem_toAddSubgroup, AddSubgroup.mem_map, AddSubgroup.mem_comap,
    AddSubgroup.coe_subtype]
  constructor
  · intro hy
    exact ⟨⟨y, hy.1, Submodule.mem_top⟩, hy.2, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z.property.1, hz⟩

omit [Fintype ι] in
/-- **Index.** For `V ≤ W`, `[Λ_B(W) : Λ_B(V)] = p^{dim W - dim V}`. In particular, for a
stabilizer code with `k` logical qudits the concatenated code has `p^k` levels:
`[Λ_B(V)^⊥ : Λ_B(V)] = (p^k)²`. -/
theorem relIndex_concat [Finite ι] {V W : Submodule (ZMod p) (Symp ι (ZMod p))} (h : V ≤ W) :
    (concat B p V).toAddSubgroup.relIndex (concat B p W).toAddSubgroup =
      p ^ (finrank (ZMod p) W - finrank (ZMod p) V) := by
  rw [toAddSubgroup_concat, toAddSubgroup_concat,
    AddSubgroup.relIndex_map_map_of_injective _ _ (compDual B p).subtype_injective,
    AddSubgroup.relIndex_comap,
    AddSubgroup.map_comap_eq_self_of_surjective classHom_surjective]
  exact relIndex_toAddSubgroup_zmod h

/-! ### The square base code -/

section Square

variable (p)

theorem syn_squareCode_inr {z : Symp Unit ℝ}
    (hz : z ∈ symplecticDual (squareCode Unit p (Fact.out : p.Prime).pos).carrier) :
    ((squareCode Unit p (Fact.out : p.Prime).pos).syn (Sum.inr ()) z : ℝ) =
      Real.sqrt p * z (Sum.inl ()) := by
  rw [Code.syn_spec _ hz]
  change Symp.form ((squareLattice Unit p (Fact.out : p.Prime).pos).gen _) z = _
  rw [squareLattice_gen_apply, form_single_inr]

theorem syn_squareCode_inl {z : Symp Unit ℝ}
    (hz : z ∈ symplecticDual (squareCode Unit p (Fact.out : p.Prime).pos).carrier) :
    ((squareCode Unit p (Fact.out : p.Prime).pos).syn (Sum.inl ()) z : ℝ) =
      -(Real.sqrt p * z (Sum.inr ())) := by
  rw [Code.syn_spec _ hz]
  change Symp.form ((squareLattice Unit p (Fact.out : p.Prime).pos).gen _) z = _
  rw [squareLattice_gen_apply, form_single_inl]

omit [Fintype ι] in
/-- **The square base code gives Construction A**: concatenating the square GKP code with `p`
levels with `V` gives the lattice `Λ_p(V) = {u/√p : u mod p ∈ V}` of
`FTQCLean.Codes.Bosonic.GKPQudit`. -/
theorem concat_squareCode (V : Submodule (ZMod p) (Symp ι (ZMod p))) :
    concat (squareCode Unit p (Fact.out : p.Prime).pos) p V = quditConstructionA p V := by
  have hp : Real.sqrt p ≠ 0 := (sqrt_prime_pos p).ne'
  ext y
  rw [mem_concat, mem_quditConstructionA]
  constructor
  · rintro ⟨hc, hv⟩
    have hint : ∀ i, ∃ k : ℤ, Real.sqrt p * y i = k := by
      rintro (j | j)
      · exact mem_symplecticDual_squareCode.1 (hc j) (Sum.inl ())
      · exact mem_symplecticDual_squareCode.1 (hc j) (Sum.inr ())
    choose u hu using hint
    refine ⟨u, ?_, ?_⟩
    · convert hv using 1
      funext i
      rcases i with j | j
      · simp only [reduceModP_apply, classVec, Sum.elim_inl]
        congr 1
        exact_mod_cast ((syn_squareCode_inr p (hc j)).trans (hu (Sum.inl j))).symm
      · simp only [reduceModP_apply, classVec, Sum.elim_inr]
        congr 1
        have h := syn_squareCode_inl p (hc j)
        have h' : ((u (Sum.inr j) : ℤ) : ℝ) =
            ((-(squareCode Unit p (Fact.out : p.Prime).pos).syn (Sum.inl ()) (comp j y) : ℤ) :
              ℝ) := by
          rw [Int.cast_neg, h, neg_neg, ← hu]; rfl
        exact_mod_cast h'
    · funext i
      rw [embedSqrt_apply, ← hu i]
      field_simp
  · rintro ⟨u, hu, rfl⟩
    have hc : ∀ j, comp j (embedSqrt p u) ∈
        symplecticDual (squareCode Unit p (Fact.out : p.Prime).pos).carrier := by
      intro j
      refine mem_symplecticDual_squareCode.2 ?_
      rintro (⟨⟩ | ⟨⟩)
      · exact ⟨u (Sum.inl j), by
          change Real.sqrt p * embedSqrt p u (Sum.inl j) = _
          rw [embedSqrt_apply]; field_simp⟩
      · exact ⟨u (Sum.inr j), by
          change Real.sqrt p * embedSqrt p u (Sum.inr j) = _
          rw [embedSqrt_apply]; field_simp⟩
    refine ⟨hc, ?_⟩
    convert hu using 1
    funext i
    rcases i with j | j
    · simp only [reduceModP_apply, classVec, Sum.elim_inl]
      congr 1
      have h := syn_squareCode_inr p (hc j)
      have : Real.sqrt p * comp j (embedSqrt p u) (Sum.inl ()) = u (Sum.inl j) := by
        change Real.sqrt p * embedSqrt p u (Sum.inl j) = _
        rw [embedSqrt_apply]; field_simp
      exact_mod_cast h.trans this
    · simp only [reduceModP_apply, classVec, Sum.elim_inr]
      congr 1
      have h := syn_squareCode_inl p (hc j)
      have : Real.sqrt p * comp j (embedSqrt p u) (Sum.inr ()) = u (Sum.inr j) := by
        change Real.sqrt p * embedSqrt p u (Sum.inr j) = _
        rw [embedSqrt_apply]; field_simp
      have h' : ((-(squareCode Unit p (Fact.out : p.Prime).pos).syn (Sum.inl ())
          (comp j (embedSqrt p u)) : ℤ) : ℝ) = ((u (Sum.inr j) : ℤ) : ℝ) := by
        rw [Int.cast_neg, h, neg_neg, this]
      exact_mod_cast h'

end Square

end GKP

/-! ## Concatenation with qubit and qudit stabilizer codes -/

namespace StabCode

variable {ι : Type*} [Fintype ι]

/-- The stabilizer lattice of the qubit stabilizer code `S` concatenated with a single-mode GKP
qubit code `B`. -/
noncomputable def gkpConcat (B : GKP.Code Unit) (S : StabCode ι) : Submodule ℤ (Symp ι ℝ) :=
  GKP.concat B 2 S.hat

theorem symplecticDual_gkpConcat {B : GKP.Code Unit} (hB : B.numLevels = 2) (S : StabCode ι) :
    GKP.symplecticDual (S.gkpConcat B) = GKP.concat B 2 (Symp.dual S.hat) :=
  GKP.symplecticDual_concat hB S.hat

/-- **Levels of the concatenated code**: a qubit stabilizer code with `k` logical qubits
concatenated with a single-mode qubit code has `2^k` levels: `[Λ^⊥ : Λ] = (2^k)²`. -/
theorem relIndex_gkpConcat {B : GKP.Code Unit} (hB : B.numLevels = 2) (S : StabCode ι) :
    (S.gkpConcat B).toAddSubgroup.relIndex (GKP.symplecticDual (S.gkpConcat B)).toAddSubgroup =
      (2 ^ S.numLogical) ^ 2 := by
  rw [symplecticDual_gkpConcat hB, gkpConcat, GKP.relIndex_concat S.hat_le_dual]
  have h := Symp.finrank_add_finrank_dual S.hat
  have hk := S.rank_add_numLogical
  rw [rank] at hk
  rw [← pow_mul]
  congr 1
  simp only [F2] at h hk ⊢
  omega

theorem gkpConcat_le_symplecticDual {B : GKP.Code Unit} (hB : B.numLevels = 2) (S : StabCode ι) :
    S.gkpConcat B ≤ GKP.symplecticDual (S.gkpConcat B) :=
  fun _ hy _ hx => GKP.concat_isIntegral hB S.isIsotropic_hat hx hy

/-- **Distance of the concatenated code**: a qubit stabilizer code of distance at least `d`
concatenated with a single-mode qubit code of distance at least `δ` has distance at least
`√d δ`. -/
theorem distGE_gkpConcat {B : GKP.Code Unit} (hB : B.numLevels = 2) {δ : ℝ} (hδ : 0 ≤ δ)
    (hBδ : B.DistGE δ) {S : StabCode ι} {d : ℕ} (hS : S.DistGE d) :
    GKP.DistGE (S.gkpConcat B) (Real.sqrt d * δ) := by
  intro y hy hyL
  rw [symplecticDual_gkpConcat hB] at hy
  refine GKP.distGE_concat hB (V := S.hat) (W := Symp.dual S.hat) (fun w hw hwV => ?_) hδ hBδ
    hy hyL
  by_contra hlt
  exact hwV ((distGE_iff_symp.1 hS) w hw (not_le.1 hlt))

/-- **The hexagonal GKP code concatenated with a qubit stabilizer code**: if `S` has distance at
least `d`, the concatenated code has distance at least `√d · 3^{-1/4}`. -/
theorem distGE_hexConcat {S : StabCode ι} {d : ℕ} (hS : S.DistGE d) :
    GKP.DistGE (S.gkpConcat GKP.hexCode) (Real.sqrt d * (Real.sqrt (Real.sqrt 3))⁻¹) :=
  distGE_gkpConcat GKP.hexCode_numLevels (by positivity) GKP.hexCode_distGE hS

end StabCode

namespace QuditStabCode

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]

/-- The stabilizer lattice of the qudit stabilizer code `S` concatenated with a single-mode GKP
code `B` with `p` levels. -/
noncomputable def gkpConcat (B : GKP.Code Unit) (S : QuditStabCode p ι) : Submodule ℤ (Symp ι ℝ) :=
  GKP.concat B p S.hat

/-- With the square base code the concatenated code is the GKP code `S.gkp` of
`FTQCLean.Codes.Bosonic.GKPQudit`. -/
theorem gkpConcat_squareCode (S : QuditStabCode p ι) :
    S.gkpConcat (GKP.squareCode Unit p (Fact.out : p.Prime).pos) = S.gkp :=
  GKP.concat_squareCode p S.hat

theorem symplecticDual_gkpConcat {B : GKP.Code Unit} (hB : B.numLevels = p)
    (S : QuditStabCode p ι) :
    GKP.symplecticDual (S.gkpConcat B) = GKP.concat B p (Symp.dual S.hat) :=
  GKP.symplecticDual_concat hB S.hat

/-- **Levels of the concatenated code**: a qudit stabilizer code with `k` logical qudits
concatenated with a single-mode code with `p` levels has `p^k` levels: `[Λ^⊥ : Λ] = (p^k)²`. -/
theorem relIndex_gkpConcat {B : GKP.Code Unit} (hB : B.numLevels = p) (S : QuditStabCode p ι) :
    (S.gkpConcat B).toAddSubgroup.relIndex (GKP.symplecticDual (S.gkpConcat B)).toAddSubgroup =
      (p ^ S.numLogical) ^ 2 := by
  rw [symplecticDual_gkpConcat hB, gkpConcat, GKP.relIndex_concat S.hat_le_dual]
  have h := Symp.finrank_add_finrank_dual S.hat
  have hk := S.rank_add_numLogical
  rw [rank] at hk
  rw [← pow_mul]
  congr 1
  omega

/-- **Distance of the concatenated code**: a qudit stabilizer code of distance at least `d`
concatenated with a single-mode code with `p` levels and distance at least `δ` has distance at
least `√d δ`. -/
theorem distGE_gkpConcat {B : GKP.Code Unit} (hB : B.numLevels = p) {δ : ℝ} (hδ : 0 ≤ δ)
    (hBδ : B.DistGE δ) {S : QuditStabCode p ι} {d : ℕ} (hS : S.DistGE d) :
    GKP.DistGE (S.gkpConcat B) (Real.sqrt d * δ) := by
  intro y hy hyL
  rw [symplecticDual_gkpConcat hB] at hy
  refine GKP.distGE_concat hB (V := S.hat) (W := Symp.dual S.hat) (fun w hw hwV => ?_) hδ hBδ
    hy hyL
  by_contra hlt
  exact hwV ((distGE_iff_symp.1 hS) w hw (not_le.1 hlt))

end QuditStabCode
