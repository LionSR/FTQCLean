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

section Structure

variable (Y : J → D → ZMod 2) (T : D → D → D → ZMod 2)

omit [DecidableEq D] in
/-- Basic facts about the columns of a matrix of odd rows of a non-degenerate pure-cubic gate:
they are independent and self-orthogonal, `𝟙` is orthogonal to them and not in their span,
and pairing with them is onto `𝔽₂^D`. -/
lemma column_facts (hJ : Nonempty J) (hA : ∀ a b, ∑ j, Y j a * Y j b = 0)
    (hT : ∀ a b c, ∑ j, Y j a * Y j b * Y j c = T a b c)
    (hrad : ∀ w : D → ZMod 2, (∀ b c, ∑ a, w a * T a b c = 0) → w = 0) :
    Function.Injective (Matrix.of Y).mulVecLin ∧ (Matrix.of Y)ᵀ * Matrix.of Y = 0 ∧
    (∀ e : D → ZMod 2, ∃ d, (Matrix.of Y)ᵀ *ᵥ d = e) ∧
    (Matrix.of Y)ᵀ *ᵥ (fun _ => (1 : ZMod 2)) = 0 ∧
    (∀ w, Matrix.of Y *ᵥ w ≠ fun _ => 1) := by
  classical
  set M : Matrix J D (ZMod 2) := Matrix.of Y with hM
  have hMv : ∀ w j, (M *ᵥ w) j = ∑ a, Y j a * w a := fun w j => rfl
  have hMtv : ∀ v a, (Mᵀ *ᵥ v) a = ∑ j, Y j a * v j := fun v a => rfl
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
  have hMtM : Mᵀ * M = 0 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hM, Matrix.of_apply, Matrix.zero_apply]
    exact hA a b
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
  have hsumY : ∀ a, ∑ j, Y j a = 0 := by
    intro a; rw [← hA a a]; exact Finset.sum_congr rfl fun j _ => (zmod2_sq _).symm
  have hone_ker : Mᵀ *ᵥ (fun _ => (1 : ZMod 2)) = 0 := by
    funext a; rw [hMtv]; simpa using hsumY a
  have hone_nr : ∀ w, M *ᵥ w ≠ fun _ => 1 := by
    intro w hw
    have hw0 : w = 0 := by
      apply hrad
      intro b c
      rw [slice, hw]
      simpa using hA b c
    obtain ⟨j⟩ := hJ
    have := congrFun hw j
    simp [hw0] at this
  exact ⟨hinj, hMtM, hsurjT, hone_ker, hone_nr⟩

omit [DecidableEq D] in
/-- `⟨·, 𝟙⟩` cannot vanish on `L^⊥`: otherwise appending the column `𝟙` would keep `L^⊥` and
raise the rank. -/
lemma rank_contradiction (M : Matrix J D (ZMod 2)) (hinj : Function.Injective M.mulVecLin)
    (hone_nr : ∀ w, M *ᵥ w ≠ fun _ => 1)
    (hker : finrank (ZMod 2) (LinearMap.ker Mᵀ.mulVecLin) + Fintype.card D = Fintype.card J)
    (hno : ∀ z, Mᵀ *ᵥ z = 0 → z ⬝ᵥ (fun _ => (1 : ZMod 2)) = 0) : False := by
  classical
  let M' : Matrix J (Option D) (ZMod 2) := Matrix.of fun j x => x.elim 1 (M j)
  have hM'v : ∀ u : Option D → ZMod 2,
      M' *ᵥ u = M *ᵥ (fun a => u (some a)) + u none • (fun _ => (1 : ZMod 2)) := by
    intro u; funext j
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, M', Matrix.of_apply, Option.elim,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hinj' : Function.Injective M'.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have hu' : M' *ᵥ u = 0 := hu
    rw [hM'v] at hu'
    have hnone : u none = 0 := by
      by_contra h
      have h1 : u none = 1 := by generalize u none = z at h ⊢; revert z; decide
      apply hone_nr (fun a => u (some a))
      rw [h1, one_smul] at hu'
      funext j
      have := congrFun hu' j
      simp only [Pi.add_apply, Pi.zero_apply] at this
      generalize (M *ᵥ fun a => u (some a)) j = z at this ⊢; revert z; decide
    rw [hnone, zero_smul, add_zero] at hu'
    have hs : (fun a => u (some a)) = 0 := hinj (by
      rw [Matrix.mulVecLin_apply, hu', map_zero])
    funext x; cases x with
    | none => exact hnone
    | some a => exact congrFun hs a
  have hker' : LinearMap.ker M'ᵀ.mulVecLin = LinearMap.ker Mᵀ.mulVecLin := by
    ext v
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    constructor
    · intro h; funext a
      have := congrFun h (some a)
      simpa [Matrix.mulVec, dotProduct, M', Matrix.transpose_apply] using this
    · intro h; funext x
      cases x with
      | none =>
        have := hno v h
        simpa [Matrix.mulVec, dotProduct, M', Matrix.transpose_apply, mul_comm] using this
      | some a =>
        have := congrFun h a
        simpa [Matrix.mulVec, dotProduct, M', Matrix.transpose_apply] using this
  have hr' : finrank (ZMod 2) (LinearMap.range M'.mulVecLin) = Fintype.card D + 1 := by
    rw [LinearMap.finrank_range_of_inj hinj', finrank_fintype_fun_eq_card, Fintype.card_option]
  have hrT' : finrank (ZMod 2) (LinearMap.range M'ᵀ.mulVecLin) = Fintype.card D + 1 := by
    have h1 : M'ᵀ.rank = M'.rank := Matrix.rank_transpose M'
    rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin] at h1
    rw [h1, hr']
  have := LinearMap.finrank_range_add_finrank_ker M'ᵀ.mulVecLin
  rw [hrT', finrank_fintype_fun_eq_card, hker'] at this
  omega

omit [DecidableEq D] in
/-- At `2|D| + 1` or `2|D| + 2` rows: some `z₀ ⊥ L` has `⟨z₀, 𝟙⟩ = 1`, and every vector of
`L^⊥` orthogonal to `𝟙` lies in `L + ⟨𝟙⟩`. -/
lemma kernel_decomp (M : Matrix J D (ZMod 2)) (hinj : Function.Injective M.mulVecLin)
    (hMtM : Mᵀ * M = 0) (hone_ker : Mᵀ *ᵥ (fun _ => (1 : ZMod 2)) = 0)
    (hone_nr : ∀ w, M *ᵥ w ≠ fun _ => 1)
    (hcard : Fintype.card J = 2 * Fintype.card D + 1 ∨
      Fintype.card J = 2 * Fintype.card D + 2) :
    (∃ z0 : J → ZMod 2, Mᵀ *ᵥ z0 = 0 ∧ z0 ⬝ᵥ (fun _ => (1 : ZMod 2)) = 1) ∧
    ∀ v : J → ZMod 2, Mᵀ *ᵥ v = 0 → v ⬝ᵥ (fun _ => (1 : ZMod 2)) = 0 →
      ∃ (w : D → ZMod 2) (r : ZMod 2), M *ᵥ w + r • (fun _ => (1 : ZMod 2)) = v := by
  classical
  set one : J → ZMod 2 := fun _ => 1 with hone
  have htrM : ∀ w, Mᵀ *ᵥ (M *ᵥ w) = 0 := by
    intro w; rw [Matrix.mulVec_mulVec, hMtM, Matrix.zero_mulVec]
  have hrange : finrank (ZMod 2) (LinearMap.range M.mulVecLin) = Fintype.card D := by
    rw [LinearMap.finrank_range_of_inj hinj, finrank_fintype_fun_eq_card]
  have hrankT : finrank (ZMod 2) (LinearMap.range Mᵀ.mulVecLin) = Fintype.card D := by
    have h1 : Mᵀ.rank = M.rank := Matrix.rank_transpose M
    rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin] at h1
    rw [h1, hrange]
  have hker : finrank (ZMod 2) (LinearMap.ker Mᵀ.mulVecLin) + Fintype.card D =
      Fintype.card J := by
    have := LinearMap.finrank_range_add_finrank_ker Mᵀ.mulVecLin
    rw [hrankT, finrank_fintype_fun_eq_card] at this
    omega
  have hone_one : one ⬝ᵥ one = (Fintype.card J : ZMod 2) := by
    simp [dotProduct, hone]
  have hdotM1 : ∀ w, (M *ᵥ w) ⬝ᵥ one = 0 := by
    intro w; rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      hone_ker, zero_dotProduct]
  have hone0 : one ≠ 0 := by
    intro h; exact hone_nr 0 (by rw [Matrix.mulVec_zero, h])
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
    · exfalso; apply hone_nr w; rw [Matrix.mulVecLin_apply] at hr; rw [← hr]; simp [hone]
  have hSdim : finrank (ZMod 2) S = Fintype.card D + 1 := by
    have := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range M.mulVecLin)
      (Submodule.span (ZMod 2) {one})
    rw [hinf, finrank_bot, hrange, finrank_span_singleton hone0] at this
    omega
  have hmemS : ∀ v ∈ S, ∃ (w : D → ZMod 2) (r : ZMod 2), M *ᵥ w + r • one = v := by
    intro v hv
    obtain ⟨y, ⟨w, rfl⟩, z, hz, hyz⟩ := Submodule.mem_sup.mp hv
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
    exact ⟨w, r, hyz⟩
  rcases hcard with hodd | heven
  · -- `2|D| + 1` rows: `L^⊥ = L ⊕ ⟨𝟙⟩`
    have hSeq : S = LinearMap.ker Mᵀ.mulVecLin :=
      Submodule.eq_of_le_of_finrank_eq hSle (by omega)
    refine ⟨⟨one, hone_ker, by
      rw [hone_one, hodd]; push_cast; rw [show (2 : ZMod 2) = 0 from rfl]; ring⟩,
      fun v hv _ => ?_⟩
    apply hmemS
    rw [hSeq, LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hv
  · -- `2|D| + 2` rows
    have hone1 : one ⬝ᵥ one = 0 := by
      rw [hone_one, heven]; push_cast; rw [show (2 : ZMod 2) = 0 from rfl]; ring
    have hz : ∃ z0 : J → ZMod 2, Mᵀ *ᵥ z0 = 0 ∧ z0 ⬝ᵥ one = 1 := by
      by_contra hno
      have hno' : ∀ z, Mᵀ *ᵥ z = 0 → z ⬝ᵥ one = 0 := by
        intro z hz
        by_contra h
        apply hno
        refine ⟨z, hz, ?_⟩
        generalize z ⬝ᵥ one = t at h ⊢; revert t; decide
      exact rank_contradiction M hinj hone_nr hker hno'
    obtain ⟨z0, hz0, hz01⟩ := hz
    refine ⟨⟨z0, hz0, hz01⟩, fun v hv hv1 => ?_⟩
    have hz0S : z0 ∉ S := by
      intro h
      obtain ⟨w, r, hwr⟩ := hmemS z0 h
      have := congrArg (· ⬝ᵥ one) hwr
      simp only [add_dotProduct, hdotM1, smul_dotProduct, hone1, smul_zero, add_zero] at this
      rw [← this] at hz01
      exact zero_ne_one hz01
    set S' := S ⊔ Submodule.span (ZMod 2) {z0}
    have hS'le : S' ≤ LinearMap.ker Mᵀ.mulVecLin := by
      apply sup_le hSle
      rw [Submodule.span_le, Set.singleton_subset_iff]
      exact hz0
    have hinf' : S ⊓ Submodule.span (ZMod 2) {z0} = ⊥ := by
      rw [eq_bot_iff]
      rintro x ⟨hxS, hx⟩
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
      have key : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
      rcases key r with rfl | rfl
      · simp
      · simp only [one_smul] at hxS; exact absurd hxS hz0S
    have hz00 : z0 ≠ 0 := by intro h; rw [h] at hz01; simp at hz01
    have hS'dim : finrank (ZMod 2) S' = Fintype.card D + 2 := by
      have := Submodule.finrank_sup_add_finrank_inf_eq S (Submodule.span (ZMod 2) {z0})
      rw [hinf', finrank_bot, hSdim, finrank_span_singleton hz00] at this
      omega
    have hS'eq : S' = LinearMap.ker Mᵀ.mulVecLin :=
      Submodule.eq_of_le_of_finrank_eq hS'le (by omega)
    have hvS' : v ∈ S' := by rw [hS'eq, LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hv
    obtain ⟨y, hy, z, hzz, hyz⟩ := Submodule.mem_sup.mp hvS'
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hzz
    obtain ⟨w, r, hwr⟩ := hmemS y hy
    have hc : c = 0 := by
      have := congrArg (· ⬝ᵥ one) hyz
      simp only [← hwr, add_dotProduct, hdotM1, smul_dotProduct, hone1, hz01, smul_eq_mul,
        mul_zero, mul_one, zero_add] at this
      rw [this]; exact hv1
    refine ⟨w, r, ?_⟩
    rw [← hyz, hc, zero_smul, add_zero, hwr]

end Structure

omit [Fintype D] in
/-- A totally isotropic complement dual to the columns: vectors `d_f` with `⟨d_f, c_g⟩ = δ_fg`,
`⟨d_f, 𝟙⟩ = 0` and `⟨d_f, d_h⟩ = 0`. -/
lemma exists_isotropic_dual [Finite D] (M : Matrix J D (ZMod 2)) (hMtM : Mᵀ * M = 0)
    (hsurjT : ∀ e : D → ZMod 2, ∃ d, Mᵀ *ᵥ d = e)
    (hone_ker : Mᵀ *ᵥ (fun _ => (1 : ZMod 2)) = 0)
    (z0 : J → ZMod 2) (hz0 : Mᵀ *ᵥ z0 = 0) (hz01 : z0 ⬝ᵥ (fun _ => (1 : ZMod 2)) = 1) :
    ∃ d : D → J → ZMod 2, (∀ f, Mᵀ *ᵥ d f = Pi.single f 1) ∧
      (∀ f, d f ⬝ᵥ (fun _ => (1 : ZMod 2)) = 0) ∧ ∀ f h, d f ⬝ᵥ d h = 0 := by
  classical
  have := Fintype.ofFinite D
  set one : J → ZMod 2 := fun _ => 1 with hone
  have htrM : ∀ w, Mᵀ *ᵥ (M *ᵥ w) = 0 := by
    intro w; rw [Matrix.mulVec_mulVec, hMtM, Matrix.zero_mulVec]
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
  set d1 : D → J → ZMod 2 := fun f => d0 f + (d0 f ⬝ᵥ one) • z0 with hd1def
  have hd1 : ∀ f, Mᵀ *ᵥ d1 f = Pi.single f 1 := by
    intro f; simp [hd1def, Matrix.mulVec_add, Matrix.mulVec_smul, hz0, hd0]
  have hd1s : ∀ f, d1 f ⬝ᵥ one = 0 := by
    intro f
    simp only [hd1def, add_dotProduct, smul_dotProduct, hz01, smul_eq_mul, mul_one]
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

/-- **Quartic lifting** (new). If `Y` has `2|D| + 1` or `2|D| + 2` rows, its columns are
self-orthogonal, its triple products are the cubic form `T`, and `T` has zero radical, then the
quartic lifting system of `T` is solvable. -/
theorem quarticLiftable_of_tight (Y : J → D → ZMod 2) (T : D → D → D → ZMod 2)
    (hA : ∀ a b, ∑ j, Y j a * Y j b = 0)
    (hT : ∀ a b c, ∑ j, Y j a * Y j b * Y j c = T a b c)
    (hrad : ∀ w : D → ZMod 2, (∀ b c, ∑ a, w a * T a b c = 0) → w = 0)
    (hcard : Fintype.card J = 2 * Fintype.card D + 1 ∨
      Fintype.card J = 2 * Fintype.card D + 2) : QuarticLiftable T := by
  classical
  have hJ : Nonempty J := by
    rw [← Fintype.card_pos_iff]; omega
  obtain ⟨hinj, hMtM, hsurjT, hone_ker, hone_nr⟩ := column_facts Y T hJ hA hT hrad
  obtain ⟨⟨z0, hz0, hz01⟩, hK⟩ := kernel_decomp _ hinj hMtM hone_ker hone_nr hcard
  obtain ⟨d, hd, hds, hdd⟩ := exists_isotropic_dual _ hMtM hsurjT hone_ker z0 hz0 hz01
  set M : Matrix J D (ZMod 2) := Matrix.of Y with hM
  set one : J → ZMod 2 := fun _ => 1 with hone
  have hMv : ∀ w j, (M *ᵥ w) j = ∑ a, Y j a * w a := fun w j => rfl
  have hMtv : ∀ v a, (Mᵀ *ᵥ v) a = ∑ j, Y j a * v j := fun v a => rfl
  have htrM : ∀ w, Mᵀ *ᵥ (M *ᵥ w) = 0 := by
    intro w; rw [Matrix.mulVec_mulVec, hMtM, Matrix.zero_mulVec]
  have hdotM : ∀ (v : J → ZMod 2) (w : D → ZMod 2), v ⬝ᵥ (M *ᵥ w) = (Mᵀ *ᵥ v) ⬝ᵥ w := by
    intro v w
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hdotMM : ∀ w w' : D → ZMod 2, (M *ᵥ w) ⬝ᵥ (M *ᵥ w') = 0 := by
    intro w w'; rw [hdotM, htrM, zero_dotProduct]
  have hdotM1 : ∀ w, (M *ᵥ w) ⬝ᵥ one = 0 := by
    intro w; rw [dotProduct_comm, hdotM, hone_ker, zero_dotProduct]
  have hsum_dot : ∀ v : J → ZMod 2, ∑ j, v j = v ⬝ᵥ one := by
    intro v; simp [dotProduct, hone]
  have hdM : ∀ f (w : D → ZMod 2), d f ⬝ᵥ (M *ᵥ w) = w f := by
    intro f w; rw [hdotM, hd, single_dotProduct, one_mul]
  -- uniqueness of the decomposition `M w + r 𝟙`
  have huniq : ∀ (w w' : D → ZMod 2) (r r' : ZMod 2),
      M *ᵥ w + r • one = M *ᵥ w' + r' • one → w = w' ∧ r = r' := by
    intro w w' r r' h
    have hrr : r = r' := by
      by_contra hne
      have h1 : r - r' = 1 := by
        generalize r = x at hne ⊢; generalize r' = y at hne ⊢; revert x y; decide
      apply hone_nr (w' - w)
      rw [Matrix.mulVec_sub]
      funext j
      have := congrFun h j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hone, mul_one] at this
      simp only [Pi.sub_apply]
      linear_combination -this + h1
    subst hrr
    exact ⟨hinj (by rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]; simpa using h), rfl⟩
  -- symmetry of `T`
  have hT12 : ∀ a b c, T a b c = T b a c := by
    intro a b c; rw [← hT, ← hT]; exact Finset.sum_congr rfl fun j _ => by ring
  have hT13 : ∀ a b c, T a b c = T c b a := by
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
  have hv2 : ∀ a b, v a b ⬝ᵥ one = 0 := by
    intro a b
    simp only [hv, sub_dotProduct, sum_dotProduct, smul_dotProduct, hds, smul_zero,
      Finset.sum_const_zero, sub_zero]
    rw [← hsum_dot]
    exact hA a b
  choose α ρ hα using fun a b => hK (v a b) (hv1 a b) (hv2 a b)
  have hρ : ∀ a b, ρ a b * (one ⬝ᵥ one) = 0 := by
    intro a b
    have := hv2 a b
    rw [← hα, add_dotProduct, hdotM1, zero_add, smul_dotProduct, smul_eq_mul] at this
    exact this
  have hrdec : ∀ a b, r a b = M *ᵥ α a b + ρ a b • one + ∑ h, T a b h • d h := by
    intro a b; rw [hα]; simp only [hv, sub_add_cancel]
  refine ⟨α, ?_, ?_, ?_⟩
  · intro a
    have hTaa : ∀ h, T a a h = 0 := by
      intro h
      rw [← hT, ← hA a h]
      exact Finset.sum_congr rfl fun j _ => by rw [zmod2_sq]
    have e : M *ᵥ α a a + ρ a a • one = M *ᵥ Pi.single a 1 + (0 : ZMod 2) • one := by
      rw [hα]
      simp only [hv, hTaa, zero_smul, Finset.sum_const_zero, sub_zero, add_zero]
      funext j
      simp [hr, hMv, Pi.single_apply, zmod2_sq]
    exact (huniq _ _ _ _ e).1
  · intro a b
    have e : M *ᵥ α a b + ρ a b • one = M *ᵥ α b a + ρ b a • one := by
      rw [hα, hα]
      simp only [hv, hr, hT12 a b]
      congr 1
      funext j; ring
    exact (huniq _ _ _ _ e).1
  · -- the quartic moments
    have hS : ∀ (t : D → ZMod 2) (u : J → ZMod 2),
        (∑ h, t h • d h) ⬝ᵥ u = ∑ h, t h * (d h ⬝ᵥ u) := by
      intro t u; rw [sum_dotProduct]; simp only [smul_dotProduct, smul_eq_mul]
    have hSS : ∀ t t' : D → ZMod 2, (∑ h, t h • d h) ⬝ᵥ (∑ h, t' h • d h) = 0 := by
      intro t t'
      rw [hS]
      refine Finset.sum_eq_zero fun h _ => ?_
      rw [dotProduct_comm, hS]
      simp [dotProduct_comm _ (d h), hdd]
    have hS1 : ∀ t : D → ZMod 2, (∑ h, t h • d h) ⬝ᵥ one = 0 := by
      intro t; rw [hS]; simp [hds]
    have hquart : ∀ a b c g, ∑ j, Y j a * Y j b * Y j c * Y j g = liftForm T α a b c g := by
      intro a b c g
      have : ∑ j, Y j a * Y j b * Y j c * Y j g = r a b ⬝ᵥ r c g := by
        simp only [dotProduct, hr]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [this, hrdec, hrdec]
      simp only [add_dotProduct, dotProduct_add, hdotMM, hSS, smul_dotProduct, dotProduct_smul,
        hdotM1, hS1, smul_eq_mul, zero_add, add_zero]
      rw [dotProduct_comm one (M *ᵥ _), hdotM1, mul_zero, zero_add,
        dotProduct_comm one (∑ h, T c g h • d h), hS1, mul_zero, add_zero,
        dotProduct_comm (M *ᵥ α a b), hS, hS]
      have h11 : ρ c g * (ρ a b * (one ⬝ᵥ one)) = 0 := by rw [hρ, mul_zero]
      rw [h11, add_zero]
      simp only [hdM, liftForm]
      rw [add_comm]
      congr 1
      exact Finset.sum_congr rfl fun e _ => by rw [hT13 e c g, hT12 g c e]; ring
    intro a b c g
    rw [← hquart, ← hquart]
    exact Finset.sum_congr rfl fun j _ => by ring

/-- **The floor plus two** (new). If `∑ⱼ kⱼ [ℓⱼ(x)] = φ x + c`, where `φ` is pure-cubic with a
non-degenerate cubic form `T` on `n ≥ 1` qubits whose quartic lifting system has no solution,
then at least `2n + 3` coefficients are odd. -/
theorem oddCount_ge_of_not_liftable {L : List (Term D)} {φ : (D → ZMod 2) → ZMod 8}
    {T : D → D → D → ZMod 2} {c : ZMod 8} (hL : ∀ x, evalTerms L x = φ x + c)
    (hφ : IsPureCubic φ T) (hT : Nondegenerate T) (hlift : ¬ QuarticLiftable (cubicForm T))
    [Nonempty D] : 2 * Fintype.card D + 3 ≤ oddCount L := by
  obtain ⟨Y, hA, hT3⟩ := exists_oddRows_of_pureCubic hL hφ
  have h1 := oddCount_ge_of_pureCubic hL hφ hT
  by_contra hlt
  have hcard : Fintype.card (Fin (oddCount L)) = 2 * Fintype.card D + 1 ∨
      Fintype.card (Fin (oddCount L)) = 2 * Fintype.card D + 2 := by
    simp only [Fintype.card_fin]; omega
  exact hlift (quarticLiftable_of_tight Y (cubicForm T) hA hT3 hT hcard)

namespace Circuit

/-- **The floor plus two for Hadamard-free circuits** (new). Every Hadamard-free
`{CNOT, X, T}` circuit with clean ancillas implementing a pure-cubic gate on `n ≥ 1` qubits,
whose cubic form is non-degenerate and has an unsolvable quartic lifting system, has `T`-count
at least `2n + 3`: the isotropy floor `2n + 1` of arXiv:2610.01024v3 is missed by two. -/
theorem tCount_ge_of_not_liftable {A : Type*} [DecidableEq A] [Nonempty D]
    {C : List (Gate (D ⊕ A))} {φ : (D → ZMod 2) → ZMod 8} {T : D → D → D → ZMod 2}
    (h : Implements C φ) (hφ : IsPureCubic φ T) (hT : Nondegenerate T)
    (hlift : ¬ QuarticLiftable (cubicForm T)) : 2 * Fintype.card D + 3 ≤ tCount C := by
  obtain ⟨L, c, hcount, hL⟩ := implements_terms h
  rw [← hcount]
  exact oddCount_ge_of_not_liftable hL hφ hT hlift

end Circuit

end TCount
