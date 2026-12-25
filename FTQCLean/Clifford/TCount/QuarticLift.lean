/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.TCount.HadamardFree

/-!
# The quartic lifting obstruction

This file proves a new necessary condition for the isotropy floor `2n + 1` of a non-degenerate
pure-cubic gate to be attained by a Hadamard-free circuit.

Let `Y : J → D → ZMod 2` be the odd parities of a phase polynomial for such a gate, as in
`TCount.isotropy_floor`, and suppose `|J| = 2 |D| + 1`. Write `c_a ∈ 𝔽₂^J` for the columns and
`L` for their span. Then `L^⊥ = L ⊕ ⟨𝟙⟩`, so `𝔽₂^J = L ⊕ ⟨𝟙⟩ ⊕ D'` for a complement `D'` that
can be chosen totally isotropic, orthogonal to `𝟙`, and dual to the columns. Writing every
product of two columns in this decomposition,
`c_a ∘ c_b = ∑ₑ αᵃᵇₑ c_e + ∑_f T(a,b,f) d_f`, and pairing two such products gives the quartic
moments
`∑ⱼ c_a c_b c_c c_g = ∑ₑ αᵃᵇₑ T(e,c,g) + ∑_f T(a,b,f) α^{cg}_f`.
The left side is symmetric in `a, b, c, g`. Hence the *quartic lifting system*

* `αᵃᵃ = e_a`,  `αᵃᵇ = αᵇᵃ`,
* `F(a,b,c,g) := ∑ₑ αᵃᵇₑ T(e,c,g) + ∑_f T(a,b,f) α^{cg}_f` is invariant under `b ↔ c`,

is solvable. This is a system of linear equations over `𝔽₂` in the unknowns `α`, decided by
Gaussian elimination. When it has no solution, every representation has at least `2|D| + 2`
odd terms (`TCount.oddCount_ge_of_not_liftable`).

The obstruction is not in arXiv:2610.01024v3; it gives a computable sufficient condition for
the failure of the floor (its Open Problem 2 asks which pure-cubic gates attain it).
-/

open Module Matrix

namespace TCount

variable {J D : Type*} [Fintype J] [Fintype D] [DecidableEq D]

/-- The form `F(a,b,c,g) = ∑ₑ αᵃᵇₑ T(e,c,g) + ∑_f T(a,b,f) α^{cg}_f` of the quartic lifting
system. -/
def liftForm (T α : D → D → D → ZMod 2) (a b c g : D) : ZMod 2 :=
  ∑ e, α a b e * T e c g + ∑ f, T a b f * α c g f

/-- The quartic lifting system for the cubic form `T` (extended by zero to coincident indices)
is solvable. -/
def QuarticLiftable (T : D → D → D → ZMod 2) : Prop :=
  ∃ α : D → D → D → ZMod 2, (∀ a, α a a = Pi.single a 1) ∧ (∀ a b, α a b = α b a) ∧
    ∀ a b c g, liftForm T α a b c g = liftForm T α a c b g

omit [Fintype D] [DecidableEq D] in
lemma zmod2_sq (z : ZMod 2) : z * z = z := by revert z; decide

omit [DecidableEq D] in
/-- The column space of a tight matrix: `L^⊥ = L ⊕ ⟨𝟙⟩`, the columns are independent, and
their pairings with vectors of `𝔽₂^J` are onto. -/
lemma tight_structure (Y : J → D → ZMod 2) (T : D → D → D → ZMod 2)
    (hA : ∀ a b, ∑ j, Y j a * Y j b = 0)
    (hT : ∀ a b c, ∑ j, Y j a * Y j b * Y j c = T a b c)
    (hrad : ∀ w : D → ZMod 2, (∀ b c, ∑ a, w a * T a b c = 0) → w = 0)
    (hcard : Fintype.card J = 2 * Fintype.card D + 1) :
    Function.Injective (Matrix.of Y).mulVecLin ∧
    (∀ e : D → ZMod 2, ∃ d, (Matrix.of Y)ᵀ *ᵥ d = e) ∧
    (∀ v : J → ZMod 2, (Matrix.of Y)ᵀ *ᵥ v = 0 → ∑ j, v j = 0 →
      ∃ w, Matrix.of Y *ᵥ w = v) ∧
    (Fintype.card J : ZMod 2) = 1 := by
  classical
  set M : Matrix J D (ZMod 2) := Matrix.of Y with hM
  have hMv : ∀ w j, (M *ᵥ w) j = ∑ a, Y j a * w a := fun w j => rfl
  have hMtv : ∀ v a, (Mᵀ *ᵥ v) a = ∑ j, Y j a * v j := fun v a => rfl
  -- a combination of columns paired against two columns is a slice of `T`
  have slice : ∀ (w : D → ZMod 2) b c, ∑ a, w a * T a b c = ∑ j, (M *ᵥ w) j * Y j b * Y j c := by
    intro w b c
    simp only [← hT, Finset.mul_sum, hMv, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
    ring
  have hinj : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    apply hrad
    intro b c
    rw [slice]
    have : M *ᵥ w = 0 := hw
    simp [this]
  have hinj' : ∀ w w', M *ᵥ w = M *ᵥ w' → w = w' := fun w w' h => hinj h
  have hMtM : Mᵀ * M = 0 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hM, Matrix.of_apply, Matrix.zero_apply]
    exact hA a b
  have htrM : ∀ w, Mᵀ *ᵥ (M *ᵥ w) = 0 := by
    intro w; rw [Matrix.mulVec_mulVec, hMtM, Matrix.zero_mulVec]
  -- ranks
  have hrange : finrank (ZMod 2) (LinearMap.range M.mulVecLin) = Fintype.card D := by
    rw [LinearMap.finrank_range_of_inj hinj, finrank_fintype_fun_eq_card]
  have hrankT : finrank (ZMod 2) (LinearMap.range Mᵀ.mulVecLin) = Fintype.card D := by
    have h1 : Mᵀ.rank = M.rank := Matrix.rank_transpose M
    rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin] at h1
    rw [h1, hrange]
  have hsurjT : ∀ e : D → ZMod 2, ∃ d, Mᵀ *ᵥ d = e := by
    have : LinearMap.range Mᵀ.mulVecLin = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [hrankT, finrank_fintype_fun_eq_card]
    intro e
    have he : e ∈ LinearMap.range Mᵀ.mulVecLin := by rw [this]; trivial
    obtain ⟨d, hd⟩ := he
    exact ⟨d, hd⟩
  have hker : finrank (ZMod 2) (LinearMap.ker Mᵀ.mulVecLin) = Fintype.card D + 1 := by
    have := LinearMap.finrank_range_add_finrank_ker Mᵀ.mulVecLin
    rw [hrankT, finrank_fintype_fun_eq_card] at this
    omega
  -- the all-ones vector
  set one : J → ZMod 2 := fun _ => 1 with hone
  have hsumY : ∀ a, ∑ j, Y j a = 0 := by
    intro a; rw [← hA a a]; exact Finset.sum_congr rfl fun j _ => (zmod2_sq _).symm
  have hone_ker : Mᵀ *ᵥ one = 0 := by
    funext a; rw [hMtv]; simpa [hone] using hsumY a
  have hone_nr : ∀ w, M *ᵥ w ≠ one := by
    intro w hw
    have hw0 : w = 0 := by
      apply hrad
      intro b c
      rw [slice, hw]
      simpa [hone] using hA b c
    have hJ : Nonempty J := by
      rw [← Fintype.card_pos_iff]; omega
    obtain ⟨j⟩ := hJ
    have := congrFun hw j
    simp [hw0, hone] at this
  have hcardJ : (Fintype.card J : ZMod 2) = 1 := by
    rw [hcard]; push_cast
    have : (2 : ZMod 2) = 0 := rfl
    rw [this]; ring
  have hsum_one : ∀ r0 : ZMod 2, ∑ _j : J, r0 = r0 := by
    intro r0; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardJ, one_mul]
  have hsumMw : ∀ w, ∑ j, (M *ᵥ w) j = 0 := by
    intro w
    simp only [hMv]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [← Finset.sum_mul, hsumY, zero_mul]
  -- `ker Mᵀ = range M ⊕ ⟨1⟩`: an element of `ker Mᵀ` orthogonal to `1` lies in `range M`
  have hK : ∀ v, Mᵀ *ᵥ v = 0 → ∑ j, v j = 0 → ∃ w, M *ᵥ w = v := by
    intro v hv hs
    set S := LinearMap.range M.mulVecLin ⊔ Submodule.span (ZMod 2) {one}
    have hSle : S ≤ LinearMap.ker Mᵀ.mulVecLin := by
      apply sup_le
      · rintro _ ⟨w, rfl⟩
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
        exact htrM w
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        exact hone_ker
    have hinf : LinearMap.range M.mulVecLin ⊓ Submodule.span (ZMod 2) {one} = ⊥ := by
      rw [eq_bot_iff]
      rintro x ⟨⟨w, rfl⟩, hx⟩
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hx
      have hr' : r = 0 ∨ r = 1 := by clear hr; revert r; decide
      rcases hr' with rfl | rfl
      · simp only [zero_smul] at hr
        rw [Submodule.mem_bot, ← hr]
      · exfalso; apply hone_nr w; rw [Matrix.mulVecLin_apply] at hr; rw [← hr]; simp
    have hone0 : one ≠ 0 := by
      intro h
      have hJ : Nonempty J := by rw [← Fintype.card_pos_iff]; omega
      obtain ⟨j⟩ := hJ
      have := congrFun h j; simp [hone] at this
    have hSdim : finrank (ZMod 2) S = Fintype.card D + 1 := by
      have := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range M.mulVecLin)
        (Submodule.span (ZMod 2) {one})
      rw [hinf, finrank_bot, hrange, finrank_span_singleton hone0] at this
      omega
    have hSeq : S = LinearMap.ker Mᵀ.mulVecLin :=
      Submodule.eq_of_le_of_finrank_eq hSle (by rw [hSdim, hker])
    have hvS : v ∈ S := by rw [hSeq, LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hv
    obtain ⟨y, ⟨w, rfl⟩, z, hz, hyz⟩ := Submodule.mem_sup.mp hvS
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
    have hr : r = 0 := by
      have := hs
      rw [← hyz] at this
      simp only [Matrix.mulVecLin_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hone,
        mul_one, Finset.sum_add_distrib, hsumMw, zero_add] at this
      rwa [hsum_one] at this
    refine ⟨w, ?_⟩
    rw [← hyz, hr, zero_smul, add_zero, Matrix.mulVecLin_apply]
  exact ⟨hinj, hsurjT, hK, hcardJ⟩

omit [Fintype D] in
/-- A totally isotropic complement dual to the columns: vectors `d_f` with `⟨d_f, c_g⟩ = δ_fg`,
`⟨d_f, 𝟙⟩ = 0` and `⟨d_f, d_h⟩ = 0`. -/
lemma exists_isotropic_dual [Finite D] (M : Matrix J D (ZMod 2)) (hMtM : Mᵀ * M = 0)
    (hsurjT : ∀ e : D → ZMod 2, ∃ d, Mᵀ *ᵥ d = e)
    (hone_ker : Mᵀ *ᵥ (fun _ => (1 : ZMod 2)) = 0)
    (hcardJ : (Fintype.card J : ZMod 2) = 1) :
    ∃ d : D → J → ZMod 2, (∀ f, Mᵀ *ᵥ d f = Pi.single f 1) ∧
      (∀ f, d f ⬝ᵥ (fun _ => (1 : ZMod 2)) = 0) ∧ ∀ f h, d f ⬝ᵥ d h = 0 := by
  classical
  have := Fintype.ofFinite D
  set one : J → ZMod 2 := fun _ => 1 with hone
  have htrM : ∀ w, Mᵀ *ᵥ (M *ᵥ w) = 0 := by
    intro w; rw [Matrix.mulVec_mulVec, hMtM, Matrix.zero_mulVec]
  have hsum_one : ∀ r0 : ZMod 2, ∑ _j : J, r0 = r0 := by
    intro r0; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardJ, one_mul]
  -- bilinear identities
  have hdotM : ∀ (v : J → ZMod 2) (w : D → ZMod 2), v ⬝ᵥ (M *ᵥ w) = (Mᵀ *ᵥ v) ⬝ᵥ w := by
    intro v w
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hdotMM : ∀ w w' : D → ZMod 2, (M *ᵥ w) ⬝ᵥ (M *ᵥ w') = 0 := by
    intro w w'; rw [hdotM, htrM, zero_dotProduct]
  have hsum_dot : ∀ v : J → ZMod 2, ∑ j, v j = v ⬝ᵥ one := by
    intro v; simp [dotProduct, hone]
  -- dual vectors, orthogonal to `1`
  choose d0 hd0 using fun f : D => hsurjT (Pi.single f 1)
  set d1 : D → J → ZMod 2 := fun f => d0 f + (d0 f ⬝ᵥ one) • one with hd1def
  have hd1 : ∀ f, Mᵀ *ᵥ d1 f = Pi.single f 1 := by
    intro f; simp [hd1def, Matrix.mulVec_add, Matrix.mulVec_smul, hone_ker, hd0]
  have hone_one : one ⬝ᵥ one = 1 := by rw [← hsum_dot]; exact hsum_one 1
  have hd1s : ∀ f, d1 f ⬝ᵥ one = 0 := by
    intro f
    simp only [hd1def, add_dotProduct, smul_dotProduct, hone_one, smul_eq_mul, mul_one]
    generalize d0 f ⬝ᵥ one = z; revert z; decide
  -- make them totally isotropic
  set G : D → D → ZMod 2 := fun f h => d1 f ⬝ᵥ d1 h with hG
  let _ : LinearOrder D := LinearOrder.lift' (Fintype.equivFin D) (Fintype.equivFin D).injective
  set N : D → D → ZMod 2 := fun f h => if f < h then G f h else 0 with hN
  set d : D → J → ZMod 2 := fun f => d1 f + M *ᵥ N f with hddef
  have hd : ∀ f, Mᵀ *ᵥ d f = Pi.single f 1 := by
    intro f; simp [hddef, Matrix.mulVec_add, htrM, hd1]
  have hds : ∀ f, d f ⬝ᵥ one = 0 := by
    intro f
    simp only [hddef, add_dotProduct, hd1s, zero_add]
    rw [dotProduct_comm, hdotM, hone_ker, zero_dotProduct]
  have hd1M : ∀ f (w : D → ZMod 2), d1 f ⬝ᵥ (M *ᵥ w) = w f := by
    intro f w; rw [hdotM, hd1, single_dotProduct, one_mul]
  have hdd : ∀ f h, d f ⬝ᵥ d h = 0 := by
    intro f h
    simp only [hddef, add_dotProduct, dotProduct_add, hdotMM, add_zero]
    rw [hd1M, dotProduct_comm (M *ᵥ N f), hd1M]
    simp only [hN, hG]
    rcases lt_trichotomy f h with hfh | rfl | hfh
    · simp only [hfh, not_lt.mpr hfh.le, ite_true, ite_false, add_zero]
      generalize d1 f ⬝ᵥ d1 h = z; revert z; decide
    · simp only [lt_irrefl, ite_false, add_zero]
      have : d1 f ⬝ᵥ d1 f = d1 f ⬝ᵥ one := by
        simp only [dotProduct, hone, mul_one]
        exact Finset.sum_congr rfl fun j _ => zmod2_sq _
      rw [this, hd1s]
    · simp only [hfh, not_lt.mpr hfh.le, ite_true, ite_false, add_zero,
        dotProduct_comm (d1 h) (d1 f)]
      generalize d1 f ⬝ᵥ d1 h = z; revert z; decide
  have hdM : ∀ f (w : D → ZMod 2), d f ⬝ᵥ (M *ᵥ w) = w f := by
    intro f w; rw [hdotM, hd, single_dotProduct, one_mul]
  exact ⟨d, hd, hds, hdd⟩

/-- **Quartic lifting** (new). If `Y` has `2|D| + 1` rows, its columns are self-orthogonal, its
triple products are the cubic form `T`, and `T` has zero radical, then the quartic lifting
system of `T` is solvable. -/
theorem quarticLiftable_of_tight (Y : J → D → ZMod 2) (T : D → D → D → ZMod 2)
    (hA : ∀ a b, ∑ j, Y j a * Y j b = 0)
    (hT : ∀ a b c, ∑ j, Y j a * Y j b * Y j c = T a b c)
    (hrad : ∀ w : D → ZMod 2, (∀ b c, ∑ a, w a * T a b c = 0) → w = 0)
    (hcard : Fintype.card J = 2 * Fintype.card D + 1) : QuarticLiftable T := by
  classical
  obtain ⟨hinj, hsurjT, hK, hcardJ⟩ := tight_structure Y T hA hT hrad hcard
  set M : Matrix J D (ZMod 2) := Matrix.of Y with hM
  have hMv : ∀ w j, (M *ᵥ w) j = ∑ a, Y j a * w a := fun w j => rfl
  have hMtv : ∀ v a, (Mᵀ *ᵥ v) a = ∑ j, Y j a * v j := fun v a => rfl
  have hinj' : ∀ w w', M *ᵥ w = M *ᵥ w' → w = w' := fun w w' h => hinj h
  have hMtM : Mᵀ * M = 0 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hM, Matrix.of_apply, Matrix.zero_apply]
    exact hA a b
  have htrM : ∀ w, Mᵀ *ᵥ (M *ᵥ w) = 0 := by
    intro w; rw [Matrix.mulVec_mulVec, hMtM, Matrix.zero_mulVec]
  have hsumY : ∀ a, ∑ j, Y j a = 0 := by
    intro a; rw [← hA a a]; exact Finset.sum_congr rfl fun j _ => (zmod2_sq _).symm
  have hone_ker : Mᵀ *ᵥ (fun _ => (1 : ZMod 2)) = 0 := by
    funext a; rw [hMtv]; simpa using hsumY a
  obtain ⟨d, hd, hds, hdd⟩ := exists_isotropic_dual M hMtM hsurjT hone_ker hcardJ
  set one : J → ZMod 2 := fun _ => 1 with hone
  -- bilinear identities
  have hdotM : ∀ (v : J → ZMod 2) (w : D → ZMod 2), v ⬝ᵥ (M *ᵥ w) = (Mᵀ *ᵥ v) ⬝ᵥ w := by
    intro v w
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hdotMM : ∀ w w' : D → ZMod 2, (M *ᵥ w) ⬝ᵥ (M *ᵥ w') = 0 := by
    intro w w'; rw [hdotM, htrM, zero_dotProduct]
  have hsum_dot : ∀ v : J → ZMod 2, ∑ j, v j = v ⬝ᵥ one := by
    intro v; simp [dotProduct, hone]
  have hdM : ∀ f (w : D → ZMod 2), d f ⬝ᵥ (M *ᵥ w) = w f := by
    intro f w; rw [hdotM, hd, single_dotProduct, one_mul]
  -- symmetry of `T`
  have hT12 : ∀ a b c, T a b c = T b a c := by
    intro a b c; rw [← hT, ← hT]; exact Finset.sum_congr rfl fun j _ => by ring
  have hT13 : ∀ a b c, T a b c = T c b a := by
    intro a b c; rw [← hT, ← hT]; exact Finset.sum_congr rfl fun j _ => by ring
  have hT23 : ∀ a b c, T a b c = T a c b := by
    intro a b c; rw [← hT, ← hT]; exact Finset.sum_congr rfl fun j _ => by ring
  -- products of two columns
  set r : D → D → J → ZMod 2 := fun a b j => Y j a * Y j b with hr
  set v : D → D → J → ZMod 2 := fun a b => r a b - ∑ h, T a b h • d h with hv
  have hMtsum : ∀ (t : D → ZMod 2), Mᵀ *ᵥ (∑ h, t h • d h) = t := by
    intro t
    rw [Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul, hd]
    funext g
    simp [Finset.sum_apply, Pi.single_apply]
  have hv1 : ∀ a b, Mᵀ *ᵥ v a b = 0 := by
    intro a b
    simp only [hv, Matrix.mulVec_sub, hMtsum]
    funext g
    simp only [Pi.sub_apply, Pi.zero_apply, hMtv, hr]
    rw [← hT a b g, sub_eq_zero]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hv2 : ∀ a b, ∑ j, v a b j = 0 := by
    intro a b
    rw [hsum_dot]
    simp only [hv, sub_dotProduct, sum_dotProduct, smul_dotProduct, hds, smul_zero,
      Finset.sum_const_zero, sub_zero]
    rw [← hsum_dot]
    exact hA a b
  choose α hα using fun a b => hK (v a b) (hv1 a b) (hv2 a b)
  have hrdec : ∀ a b, r a b = M *ᵥ α a b + ∑ h, T a b h • d h := by
    intro a b; rw [hα]; simp only [hv, sub_add_cancel]
  refine ⟨α, ?_, ?_, ?_⟩
  · intro a
    apply hinj'
    rw [hα]
    have hTaa : ∀ h, T a a h = 0 := by
      intro h
      rw [← hT, ← hA a h]
      exact Finset.sum_congr rfl fun j _ => by rw [zmod2_sq]
    simp only [hv, hTaa, zero_smul, Finset.sum_const_zero, sub_zero]
    funext j
    simp [hr, hMv, Pi.single_apply, zmod2_sq]
  · intro a b
    apply hinj'
    rw [hα, hα]
    simp only [hv, hr, hT12 a b]
    congr 1
    funext j; ring
  · -- the quartic moments
    have hquart : ∀ a b c g, ∑ j, Y j a * Y j b * Y j c * Y j g = liftForm T α a b c g := by
      intro a b c g
      have : ∑ j, Y j a * Y j b * Y j c * Y j g = r a b ⬝ᵥ r c g := by
        simp only [dotProduct, hr]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [this, hrdec, hrdec]
      have hS : ∀ (t : D → ZMod 2) (u : J → ZMod 2),
          (∑ h, t h • d h) ⬝ᵥ u = ∑ h, t h * (d h ⬝ᵥ u) := by
        intro t u; rw [sum_dotProduct]; simp only [smul_dotProduct, smul_eq_mul]
      have hSS : ∀ t t' : D → ZMod 2, (∑ h, t h • d h) ⬝ᵥ (∑ h, t' h • d h) = 0 := by
        intro t t'
        rw [hS]
        refine Finset.sum_eq_zero fun h _ => ?_
        rw [dotProduct_comm, hS]
        simp [dotProduct_comm _ (d h), hdd]
      rw [add_dotProduct, dotProduct_add, dotProduct_add, hdotMM, hSS, zero_add, add_zero,
        dotProduct_comm (M *ᵥ α a b), hS, hS]
      simp only [hdM, liftForm]
      congr 1
      exact Finset.sum_congr rfl fun e _ => by rw [hT13 e c g, hT12 g c e]; ring
    intro a b c g
    rw [← hquart, ← hquart]
    exact Finset.sum_congr rfl fun j _ => by ring

/-- **The floor plus one** (new). If `∑ⱼ kⱼ [ℓⱼ(x)] = φ x + c`, where `φ` is pure-cubic with a
non-degenerate cubic form `T` on `n ≥ 1` qubits whose quartic lifting system has no solution,
then at least `2n + 2` coefficients are odd. -/
theorem oddCount_ge_of_not_liftable {L : List (Term D)} {φ : (D → ZMod 2) → ZMod 8}
    {T : D → D → D → ZMod 2} {c : ZMod 8} (hL : ∀ x, evalTerms L x = φ x + c)
    (hφ : IsPureCubic φ T) (hT : Nondegenerate T) (hlift : ¬ QuarticLiftable (cubicForm T))
    [Nonempty D] : 2 * Fintype.card D + 2 ≤ oddCount L := by
  obtain ⟨Y, hA, hT3⟩ := exists_oddRows_of_pureCubic hL hφ
  have h1 := oddCount_ge_of_pureCubic hL hφ hT
  by_contra hlt
  have hcard : Fintype.card (Fin (oddCount L)) = 2 * Fintype.card D + 1 := by
    simp only [Fintype.card_fin]; omega
  exact hlift (quarticLiftable_of_tight Y (cubicForm T) hA hT3 hT hcard)

namespace Circuit

/-- **The floor plus one for Hadamard-free circuits** (new). Every Hadamard-free
`{CNOT, X, T}` circuit with clean ancillas implementing a pure-cubic gate on `n ≥ 1` qubits,
whose cubic form is non-degenerate and has an unsolvable quartic lifting system, has `T`-count
at least `2n + 2`: the isotropy floor of arXiv:2610.01024v3 is not attained. -/
theorem tCount_ge_of_not_liftable {A : Type*} [DecidableEq A] [Nonempty D]
    {C : List (Gate (D ⊕ A))} {φ : (D → ZMod 2) → ZMod 8} {T : D → D → D → ZMod 2}
    (h : Implements C φ) (hφ : IsPureCubic φ T) (hT : Nondegenerate T)
    (hlift : ¬ QuarticLiftable (cubicForm T)) : 2 * Fintype.card D + 2 ≤ tCount C := by
  obtain ⟨L, c, hcount, hL⟩ := implements_terms h
  rw [← hcount]
  exact oddCount_ge_of_not_liftable hL hφ hT hlift

end Circuit

end TCount
