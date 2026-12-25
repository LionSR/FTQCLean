/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Pauli.DualBasis

/-!
# Self-dual bases of finite fields

A basis `α₀, ..., α_{m-1}` of `GF(q)` over `GF(p)` is *self-dual* when it is its own trace-dual
basis, `tr (α_i α_j) = δ_ij`. With a self-dual basis the operators `X^(α_i)` and `Z^(α_i)` of a
`q`-dimensional register are the Pauli operators of the `i`-th factor of the decomposition into
`p`-dimensional registers (Gottesman, Section 8.1.2, p. 129).

* **Existence for `q = 2 ^ m`**: the trace form of `GF(2 ^ m)` over `GF(2)` is symmetric,
  nondegenerate and not alternating (every element is a square and the trace is not zero), and
  such a form has an orthonormal basis (`ZModTwoForm.exists_isOrthonormal_card_eq`, the
  Seroussi-Lempel argument: a maximal orthonormal set is enlarged by a unit vector of its
  complement, or, when the form is alternating there, by replacing one of its vectors `e` by
  `e + u`, `e + w`, `e + u + w` for a hyperbolic pair `u, w`).
* **Non-existence for `GF(p²)`, `p` odd**: in an orthonormal basis the coordinates of `1` and of
  a square root `s` of a non-square `n ∈ GF(p)` would give `4 n = (c₀ u₁ - c₁ u₀)²` by the
  Brahmagupta-Fibonacci identity.
* The explicit trace-dual pair `1, s` and `2⁻¹, (2 n)⁻¹ s` of `GF(p²)`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 8.1.2, eqs. (8.34)-(8.37) and the remark after them, p. 129; G. Seroussi and
A. Lempel, *Factorization of symmetric matrices and trace-orthogonal bases in finite fields*,
SIAM J. Comput. 9 (1980), 758-767.

## Main definitions

* `ZModTwoForm.IsOrthonormal`.
* `TraceDualBasis.ofSelfDual`, `TraceDualBasis.IsSelfDual`.
* `QuadraticExt.basisOneS`, `QuadraticExt.traceDualOneS`.

## Main statements

* `ZModTwoForm.exists_isOrthonormal_card_eq`: symmetric non-alternating nondegenerate forms over
  `GF(2)` have orthonormal bases.
* `TraceDualBasis.exists_isSelfDual_of_char_two`: `GF(2 ^ m)` has a self-dual basis.
* `TraceDualBasis.IsSelfDual.pauliEquiv_ofZ_single`: with a self-dual basis, `Z^(α_i)` is `Z` on
  the `i`-th factor.
* `QuadraticExt.exists_mul_self_eq_algebraMap`, `QuadraticExt.trace_s`: square roots of
  non-squares in `GF(p²)` and their trace.
* `QuadraticExt.not_isSelfDual`: `GF(p²)` has no self-dual basis over `GF(p)` for odd `p`.
-/

open Module

/-! ### Orthonormal bases for symmetric forms over `GF(2)` -/

namespace ZModTwoForm

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- A finite set of vectors is orthonormal for a bilinear form `B` over `GF(2)`:
`B x x = 1` and `B x y = 0` for `x ≠ y`. -/
def IsOrthonormal (B : LinearMap.BilinForm (ZMod 2) V) (s : Finset V) : Prop :=
  (∀ x ∈ s, B x x = 1) ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → B x y = 0

theorem eq_one_of_ne_zero {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  revert a
  decide

variable {B : LinearMap.BilinForm (ZMod 2) V}

/-- An orthonormal set is linearly independent. -/
theorem IsOrthonormal.linearIndependent {s : Finset V} (h : IsOrthonormal B s) :
    LinearIndependent (ZMod 2) ((↑) : s → V) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg t
  have ht := congrArg (fun v => B v t) hg
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    map_zero, LinearMap.zero_apply] at ht
  rw [Finset.sum_eq_single t] at ht
  · rwa [h.1 t t.property, mul_one] at ht
  · intro u _ hu
    rw [h.2 u u.property t t.property fun e => hu (Subtype.ext e), mul_zero]
  · simp

/-- An orthonormal set has at most `dim V` elements. -/
theorem IsOrthonormal.card_le [FiniteDimensional (ZMod 2) V] {s : Finset V}
    (h : IsOrthonormal B s) : s.card ≤ finrank (ZMod 2) V := by
  have := h.linearIndependent.fintype_card_le_finrank
  rwa [Fintype.card_coe] at this

theorem IsOrthonormal.subset {s t : Finset V} (h : IsOrthonormal B t) (hst : s ⊆ t) :
    IsOrthonormal B s :=
  ⟨fun x hx => h.1 x (hst hx), fun x hx y hy => h.2 x (hst hx) y (hst hy)⟩

/-- Adding a unit vector orthogonal to an orthonormal set keeps it orthonormal. -/
theorem IsOrthonormal.insert [DecidableEq V] (hB : ∀ x y, B x y = B y x) {s : Finset V} {v : V}
    (h : IsOrthonormal B s) (hv : B v v = 1) (hvs : ∀ t ∈ s, B v t = 0) :
    IsOrthonormal B (insert v s) ∧ v ∉ s := by
  have hvs' : v ∉ s := fun hm => by
    have := hvs v hm
    rw [hv] at this
    exact one_ne_zero this
  refine ⟨⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩, hvs'⟩
  · rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hv
    · exact h.1 x hx
  · rw [Finset.mem_insert] at hx hy
    rcases hx with hxv | hxs <;> rcases hy with hyv | hys
    · exact absurd (hxv.trans hyv.symm) hxy
    · rw [hxv]
      exact hvs y hys
    · rw [hyv, hB]
      exact hvs x hxs
    · exact h.2 x hxs y hys hxy

variable [FiniteDimensional (ZMod 2) V]

omit [FiniteDimensional (ZMod 2) V] in
/-- Removing from `y` its components along an orthonormal set gives a vector orthogonal to the
set. -/
private theorem form_proj_eq_zero {s : Finset V}
    (h : IsOrthonormal B s) (y : V) {t : V} (ht : t ∈ s) :
    B (y - ∑ x ∈ s, B y x • x) t = 0 := by
  classical
  rw [map_sub, LinearMap.sub_apply, map_sum, LinearMap.sum_apply,
    Finset.sum_eq_single t (fun x hx hxt => by
      rw [map_smul, LinearMap.smul_apply, h.2 x hx t ht hxt, smul_zero]) (fun h' => absurd ht h'),
    map_smul, LinearMap.smul_apply, h.1 t ht, smul_eq_mul, mul_one, sub_self]

/-- **Symmetric non-alternating forms over `GF(2)` have orthonormal bases.** A symmetric
nondegenerate bilinear form `B` on a finite-dimensional space over `GF(2)` with some `B x x ≠ 0`
has an orthonormal set of `dim V` vectors. The proof enlarges a maximal orthonormal set: a
vector orthogonal to it is either a unit vector, or, the form being alternating on the
complement, a hyperbolic pair `u, w` there and a unit vector `e` of the set give the three
orthonormal vectors `e + u, e + w, e + u + w` in place of `e`. -/
theorem exists_isOrthonormal_card_eq (hB : ∀ x y, B x y = B y x)
    (hnd : ∀ x, (∀ y, B x y = 0) → x = 0) (hna : ∃ x, B x x ≠ 0) :
    ∃ s : Finset V, IsOrthonormal B s ∧ s.card = finrank (ZMod 2) V := by
  classical
  set m := finrank (ZMod 2) V
  let P : ℕ → Prop := fun k => ∃ s : Finset V, IsOrthonormal B s ∧ s.card = k
  have hP0 : P 0 := ⟨∅, ⟨by simp, by simp⟩, rfl⟩
  set K := Nat.findGreatest P m with hK
  have hPK : P K := Nat.findGreatest_spec (Nat.zero_le m) hP0
  have hgt : ∀ k, K < k → ¬ P k := by
    intro k hk ⟨s, hs, hcard⟩
    by_cases hkm : k ≤ m
    · exact Nat.findGreatest_is_greatest hk hkm ⟨s, hs, hcard⟩
    · exact hkm (hcard ▸ hs.card_le)
  obtain ⟨s, hs, hsK⟩ := hPK
  refine ⟨s, hs, ?_⟩
  have hKm : K ≤ m := hsK ▸ hs.card_le
  by_contra hne
  have hlt : K < m := lt_of_le_of_ne hKm (hsK ▸ hne)
  -- a vector outside the span of `s`
  obtain ⟨y, hy⟩ : ∃ y, y ∉ Submodule.span (ZMod 2) (s : Set V) := by
    by_contra! h
    have htop : Submodule.span (ZMod 2) (s : Set V) = ⊤ := Submodule.eq_top_iff'.2 h
    have h1 : finrank (ZMod 2) (Submodule.span (ZMod 2) (s : Set V)) ≤ s.card :=
      finrank_span_finset_le_card s
    rw [htop, finrank_top] at h1
    omega
  let proj : V → V := fun y => y - ∑ x ∈ s, B y x • x
  have hproj : ∀ y, ∀ t ∈ s, B (proj y) t = 0 := fun y t ht => form_proj_eq_zero hs y ht
  have hproj' : ∀ y, ∀ t ∈ s, B t (proj y) = 0 := fun y t ht => by rw [hB]; exact hproj y t ht
  -- extending by a unit vector orthogonal to `s` contradicts maximality
  have hno_unit : ∀ v, (∀ t ∈ s, B v t = 0) → B v v = 0 := by
    intro v hvs
    by_contra hvv
    obtain ⟨hon, hvs'⟩ := hs.insert hB (eq_one_of_ne_zero hvv) hvs
    exact hgt (K + 1) (by omega) ⟨insert v s, hon, by rw [Finset.card_insert_of_notMem hvs', hsK]⟩
  set u := proj y
  have hu0 : u ≠ 0 := by
    intro hu
    apply hy
    have : y = ∑ x ∈ s, B y x • x := sub_eq_zero.1 hu
    rw [this]
    exact Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ _ (Submodule.subset_span hx)
  have huu : B u u = 0 := hno_unit u (hproj y)
  obtain ⟨z, hz⟩ : ∃ z, B u z ≠ 0 := by
    by_contra! h
    exact hu0 (hnd u h)
  set w := proj z
  have huw : B u w = 1 := by
    apply eq_one_of_ne_zero
    have : B u w = B u z := by
      change B u (z - ∑ x ∈ s, B z x • x) = B u z
      rw [map_sub, map_sum]
      simp only [map_smul, smul_eq_mul]
      rw [Finset.sum_eq_zero fun x hx => by rw [hproj y x hx, mul_zero], sub_zero]
    rwa [this]
  have hww : B w w = 0 := hno_unit w (hproj z)
  -- `s` is not empty, since the form is not alternating
  obtain ⟨e, he⟩ : s.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    rintro rfl
    obtain ⟨x, hx⟩ := hna
    exact hno_unit x (by simp) |> hx
  have hee : B e e = 1 := hs.1 e he
  have heu : B e u = 0 := hproj' y e he
  have hue : B u e = 0 := hproj y e he
  have hew : B e w = 0 := hproj' z e he
  have hwe : B w e = 0 := hproj z e he
  have hwu : B w u = 1 := by rw [hB]; exact huw
  set s₁ := s.erase e
  have hs₁ : IsOrthonormal B s₁ := hs.subset (Finset.erase_subset e s)
  have horth : ∀ t ∈ s₁, B e t = 0 ∧ B u t = 0 ∧ B w t = 0 := fun t ht =>
    ⟨hs.2 e he t (Finset.mem_of_mem_erase ht) (Finset.ne_of_mem_erase ht).symm,
      hproj y t (Finset.mem_of_mem_erase ht), hproj z t (Finset.mem_of_mem_erase ht)⟩
  have h2 : (2 : ZMod 2) = 0 := rfl
  -- the three new unit vectors
  obtain ⟨hon₂, hn₂⟩ := hs₁.insert hB (v := e + u + w)
    (by simp only [map_add, LinearMap.add_apply, hee, heu, hew, hue, huu, huw, hwe, hwu, hww];
        decide)
    (fun t ht => by
      obtain ⟨h1, h2, h3⟩ := horth t ht
      simp only [map_add, LinearMap.add_apply, h1, h2, h3, add_zero])
  obtain ⟨hon₃, hn₃⟩ := hon₂.insert hB (v := e + w)
    (by simp only [map_add, LinearMap.add_apply, hee, hew, hwe, hww]; decide)
    (fun t ht => by
      rcases Finset.mem_insert.1 ht with rfl | ht
      · simp only [map_add, LinearMap.add_apply, hee, heu, hew, hwe, hwu, hww]
        decide
      · obtain ⟨h1, -, h3⟩ := horth t ht
        simp only [map_add, LinearMap.add_apply, h1, h3, add_zero])
  obtain ⟨hon₄, hn₄⟩ := hon₃.insert hB (v := e + u)
    (by simp only [map_add, LinearMap.add_apply, hee, heu, hue, huu]; decide)
    (fun t ht => by
      rcases Finset.mem_insert.1 ht with rfl | ht
      · simp only [map_add, LinearMap.add_apply, hee, hew, hue, huw]
        decide
      rcases Finset.mem_insert.1 ht with rfl | ht
      · simp only [map_add, LinearMap.add_apply, hee, heu, hew, hue, huu, huw]
        decide
      · obtain ⟨h1, h2, -⟩ := horth t ht
        simp only [map_add, LinearMap.add_apply, h1, h2, add_zero])
  refine hgt (K + 2) (by omega) ⟨_, hon₄, ?_⟩
  rw [Finset.card_insert_of_notMem hn₄, Finset.card_insert_of_notMem hn₃,
    Finset.card_insert_of_notMem hn₂, Finset.card_erase_of_mem he, hsK]
  have : 1 ≤ K := hsK ▸ Finset.card_pos.2 ⟨e, he⟩
  omega

end ZModTwoForm

/-! ### Self-dual trace-dual bases -/

namespace TraceDualBasis

variable {K L κ : Type*} [Field K] [CommRing L] [Algebra K L] [DecidableEq κ]

/-- A basis orthonormal for the trace form, as a trace-dual pair with `dual = prim`. -/
def ofSelfDual (b : Basis κ K L)
    (h : ∀ i j, Algebra.trace K L (b i * b j) = if i = j then 1 else 0) :
    TraceDualBasis K L κ :=
  ⟨b, b, h⟩

@[simp] theorem ofSelfDual_prim (b : Basis κ K L)
    (h : ∀ i j, Algebra.trace K L (b i * b j) = if i = j then 1 else 0) :
    (ofSelfDual b h).prim = b :=
  rfl

@[simp] theorem ofSelfDual_dual (b : Basis κ K L)
    (h : ∀ i j, Algebra.trace K L (b i * b j) = if i = j then 1 else 0) :
    (ofSelfDual b h).dual = b :=
  rfl

/-- A trace-dual pair is **self-dual** when the dual basis is the basis itself, `β_i = α_i`
(Gottesman, p. 129). -/
def IsSelfDual (D : TraceDualBasis K L κ) : Prop :=
  D.dual = D.prim

theorem isSelfDual_ofSelfDual (b : Basis κ K L)
    (h : ∀ i j, Algebra.trace K L (b i * b j) = if i = j then 1 else 0) :
    (ofSelfDual b h).IsSelfDual :=
  rfl

/-- A self-dual pair is orthonormal for the trace form. -/
theorem IsSelfDual.trace_mul {D : TraceDualBasis K L κ} (hD : D.IsSelfDual) (i j : κ) :
    Algebra.trace K L (D.prim i * D.prim j) = if i = j then 1 else 0 := by
  rw [← D.trace_mul i j, hD]

variable [Fintype κ] {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Type*} [AddCommGroup A]
  {ψ : L →+ A} {φ : K →+ A}

/-- **With a self-dual basis, `X^(α_i)` and `Z^(α_i)` are the Pauli operators of the `i`-th
factor** (Gottesman, p. 129: "In that case, `X^(α_i)` and `Z^(α_i)` simply represent the Pauli
matrices acting on the `i`th tensor factor"). -/
theorem IsSelfDual.pauliEquiv_ofZ_single {D : TraceDualBasis K L κ} (hD : D.IsSelfDual)
    (h : ∀ a, ψ a = φ (Algebra.trace K L a)) (j : ι) (i : κ) :
    D.pauliEquiv h (GenPauli.ofZ (Pi.single j (D.prim i))) = GenPauli.Z (j, i) := by
  rw [← D.pauliEquiv_ofZ_single h j i, hD]

end TraceDualBasis

/-! ### Existence of self-dual bases in characteristic two -/

namespace TraceDualBasis

variable {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]

/-- In a finite field of characteristic two some `x` has `tr (x²) ≠ 0`: the trace is not zero
and every element is a square. -/
theorem exists_trace_mul_self_ne_zero : ∃ x : F, Algebra.trace (ZMod 2) F (x * x) ≠ 0 := by
  classical
  have := Fintype.ofFinite F
  obtain ⟨t, ht⟩ : ∃ t : F, Algebra.trace (ZMod 2) F t ≠ 0 := by
    by_contra! h
    exact Algebra.trace_ne_zero (ZMod 2) F (LinearMap.ext h)
  have hcard : Fintype.card F = 2 ^ finrank (ZMod 2) F := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  have hpos : 0 < finrank (ZMod 2) F := Module.finrank_pos
  refine ⟨t ^ (2 ^ (finrank (ZMod 2) F - 1)), ?_⟩
  rwa [← pow_add, ← two_mul, ← pow_succ', Nat.sub_add_cancel hpos, ← hcard,
    FiniteField.pow_card]

/-- **Every finite field of characteristic two has a self-dual basis over `GF(2)`** (Gottesman,
p. 129: "for some fields (and in particular for `q = 2^m`, which is the most interesting case),
it is possible to simplify the decomposition by choosing the basis `{α_i}` to be self-dual").
The trace form of `GF(2^m)` over `GF(2)` is symmetric, nondegenerate and not alternating
(`tr (x²) = tr (x)`), so it has an orthonormal basis (Seroussi-Lempel). -/
theorem exists_isSelfDual_of_char_two :
    ∃ D : TraceDualBasis (ZMod 2) F (Fin (finrank (ZMod 2) F)), D.IsSelfDual := by
  classical
  obtain ⟨s, hs, hcard⟩ := ZModTwoForm.exists_isOrthonormal_card_eq
    (B := Algebra.traceForm (ZMod 2) F)
    (fun x y => by rw [Algebra.traceForm_apply, Algebra.traceForm_apply, mul_comm])
    (traceForm_nondegenerate (ZMod 2) F).1
    (by
      obtain ⟨x, hx⟩ := exists_trace_mul_self_ne_zero (F := F)
      exact ⟨x, by rwa [Algebra.traceForm_apply]⟩)
  have hcard' : Fintype.card s = finrank (ZMod 2) F := by rw [Fintype.card_coe, hcard]
  have : Nonempty s := by
    obtain ⟨x, hx⟩ := Finset.card_pos.1 (hcard ▸ (Module.finrank_pos : 0 < finrank (ZMod 2) F))
    exact ⟨⟨x, hx⟩⟩
  let b : Basis s (ZMod 2) F := basisOfLinearIndependentOfCardEqFinrank hs.linearIndependent hcard'
  let e : s ≃ Fin (finrank (ZMod 2) F) := Fintype.equivFinOfCardEq hcard'
  let b' : Basis (Fin (finrank (ZMod 2) F)) (ZMod 2) F := b.reindex e
  have hb' : ∀ i, b' i = (e.symm i : F) := fun i => by
    simp [b', b, Basis.reindex_apply]
  refine ⟨ofSelfDual b' fun i j => ?_, isSelfDual_ofSelfDual _ _⟩
  rw [hb', hb', ← Algebra.traceForm_apply]
  split_ifs with hij
  · subst hij
    exact hs.1 _ (e.symm i).property
  · exact hs.2 _ (e.symm i).property _ (e.symm j).property
      fun h => hij (e.symm.injective (Subtype.ext h))

end TraceDualBasis

/-! ### Quadratic extensions of `GF(p)`, `p` odd -/

namespace QuadraticExt

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F]

theorem two_ne_zero (hp : Odd p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h2
  have := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).1 h2
  subst this
  exact (Nat.not_even_iff_odd.2 hp) even_two

theorem ringChar_ne_two (hp : Odd p) : ringChar (ZMod p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]
  rintro rfl
  exact (Nat.not_even_iff_odd.2 hp) even_two

/-- There is a non-square in `GF(p)`, `p` odd. -/
theorem exists_not_isSquare (hp : Odd p) : ∃ n : ZMod p, ¬ IsSquare n :=
  FiniteField.exists_nonsquare (ringChar_ne_two hp)

/-- **Every element of `GF(p)` is a square in `GF(p²)`**, `p` odd. -/
theorem exists_mul_self_eq_algebraMap [Finite F] (hp : Odd p) (hF : finrank (ZMod p) F = 2)
    (n : ZMod p) : ∃ s : F, s * s = algebraMap (ZMod p) F n := by
  have := Fintype.ofFinite F
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨0, by rw [mul_zero, map_zero]⟩
  have hchar : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
  have hring : ringChar F ≠ 2 := by
    rw [ringChar.eq F p]
    rintro rfl
    exact (Nat.not_even_iff_odd.2 hp) even_two
  have ha : algebraMap (ZMod p) F n ≠ 0 := by
    rwa [ne_eq, map_eq_zero_iff _ (algebraMap (ZMod p) F).injective]
  obtain ⟨r, hr⟩ := hp
  have hcard : Fintype.card F = p ^ 2 := by
    rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card, hF]
  have hhalf : Fintype.card F / 2 = (p - 1) * (r + 1) := by
    rw [hcard, hr]
    have : (2 * r + 1) ^ 2 = 2 * (2 * r * (r + 1)) + 1 := by ring
    rw [this, Nat.add_sub_cancel]
    generalize 2 * r * (r + 1) = t
    omega
  obtain ⟨s, hs⟩ := (FiniteField.isSquare_iff hring ha).2 (by
    rw [hhalf, pow_mul, ← map_pow, ZMod.pow_card_sub_one_eq_one hn, map_one, one_pow])
  exact ⟨s, hs.symm⟩

variable {s : F} {n : ZMod p}

/-- A square root of a non-square of `GF(p)` lies outside `GF(p)`. -/
theorem notMem_range (hn : ¬ IsSquare n) (hs : s * s = algebraMap (ZMod p) F n) :
    s ∉ Set.range (algebraMap (ZMod p) F) := by
  rintro ⟨c, rfl⟩
  rw [← map_mul] at hs
  exact hn ⟨c, ((algebraMap (ZMod p) F).injective hs).symm⟩

/-- `1, s` are linearly independent when `s² = n` is a non-square of `GF(p)`. -/
theorem linearIndependent_one_s (hn : ¬ IsSquare n) (hs : s * s = algebraMap (ZMod p) F n) :
    LinearIndependent (ZMod p) ![(1 : F), s] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  by_cases hb : b = 0
  · subst hb
    rw [zero_smul, add_zero, smul_eq_zero] at hab
    exact ⟨hab.resolve_right one_ne_zero, rfl⟩
  · exfalso
    apply notMem_range hn hs
    refine ⟨-a / b, ?_⟩
    rw [Algebra.smul_def, Algebra.smul_def, mul_one] at hab
    have hb' : algebraMap (ZMod p) F b ≠ 0 := by
      rwa [ne_eq, map_eq_zero_iff _ (algebraMap (ZMod p) F).injective]
    rw [map_div₀, map_neg, div_eq_iff hb']
    linear_combination -hab

/-- The basis `1, s` of `GF(p²)`. -/
noncomputable def basisOneS (hF : finrank (ZMod p) F = 2) (hn : ¬ IsSquare n)
    (hs : s * s = algebraMap (ZMod p) F n) : Basis (Fin 2) (ZMod p) F :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_one_s hn hs) (by simp [hF])

theorem basisOneS_apply (hF : finrank (ZMod p) F = 2) (hn : ¬ IsSquare n)
    (hs : s * s = algebraMap (ZMod p) F n) (i : Fin 2) :
    basisOneS hF hn hs i = ![(1 : F), s] i := by
  simp [basisOneS, coe_basisOfLinearIndependentOfCardEqFinrank]

/-- **`tr s = 0`** for a square root `s` of a non-square of `GF(p)`. -/
theorem trace_s (hF : finrank (ZMod p) F = 2) (hn : ¬ IsSquare n)
    (hs : s * s = algebraMap (ZMod p) F n) : Algebra.trace (ZMod p) F s = 0 := by
  set b := basisOneS hF hn hs
  have hb0 : b 0 = 1 := by rw [basisOneS_apply]; rfl
  have hb1 : b 1 = s := by rw [basisOneS_apply]; rfl
  rw [Algebra.trace_eq_matrix_trace b, Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply,
    Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul,
    hb0, hb1, mul_one, hs, ← hb1, Basis.repr_self, Algebra.algebraMap_eq_smul_one, ← hb0,
    map_smul, Basis.repr_self]
  simp

/-- `tr 1 = 2` in `GF(p²)`. -/
theorem trace_algebraMap (hF : finrank (ZMod p) F = 2) (c : ZMod p) :
    Algebra.trace (ZMod p) F (algebraMap (ZMod p) F c) = 2 * c := by
  rw [Algebra.trace_algebraMap, hF, nsmul_eq_mul, Nat.cast_ofNat]

/-- The dual basis `2⁻¹, (2 n)⁻¹ s` of `1, s` is linearly independent. -/
theorem linearIndependent_dualOneS (hp : Odd p) (hn : ¬ IsSquare n)
    (hs : s * s = algebraMap (ZMod p) F n) :
    LinearIndependent (ZMod p)
      ![algebraMap (ZMod p) F 2⁻¹, algebraMap (ZMod p) F (2 * n)⁻¹ * s] := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hn ⟨0, by rw [mul_zero]⟩
  have h2 := two_ne_zero hp
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have key := linearIndependent_one_s hn hs
  rw [LinearIndependent.pair_iff] at key
  obtain ⟨h1, h3⟩ := key (a * 2⁻¹) (b * (2 * n)⁻¹) (by
      rw [mul_smul, mul_smul, ← Algebra.algebraMap_eq_smul_one, Algebra.smul_def (2 * n)⁻¹ s]
      exact hab)
  exact ⟨(mul_eq_zero.1 h1).resolve_right (inv_ne_zero h2),
    (mul_eq_zero.1 h3).resolve_right (inv_ne_zero (mul_ne_zero h2 hn0))⟩

/-- **The trace-dual pair `1, s` and `2⁻¹, (2 n)⁻¹ s`** of `GF(p²)` over `GF(p)`, for
`s² = n` a non-square and `p` odd (Gottesman, eq. (8.36)). -/
noncomputable def traceDualOneS (hp : Odd p) (hF : finrank (ZMod p) F = 2) (hn : ¬ IsSquare n)
    (hs : s * s = algebraMap (ZMod p) F n) : TraceDualBasis (ZMod p) F (Fin 2) where
  prim := basisOneS hF hn hs
  dual := basisOfLinearIndependentOfCardEqFinrank (linearIndependent_dualOneS hp hn hs)
    (by simp [hF])
  trace_mul i j := by
    have hn0 : n ≠ 0 := by
      rintro rfl
      exact hn ⟨0, by rw [mul_zero]⟩
    have h2 := two_ne_zero hp
    have htr : ∀ c : ZMod p, Algebra.trace (ZMod p) F (algebraMap (ZMod p) F c * s) = 0 :=
      fun c => by rw [← Algebra.smul_def, map_smul, trace_s hF hn hs, smul_zero]
    rw [basisOneS_apply, coe_basisOfLinearIndependentOfCardEqFinrank]
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, one_mul, ↓reduceIte]
      rw [trace_algebraMap hF, mul_inv_cancel₀ h2]
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one,
        Matrix.cons_val_one, one_mul, zero_ne_one, ↓reduceIte]
      exact htr _
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Fin.zero_eta,
        Matrix.cons_val_zero, one_ne_zero, ↓reduceIte]
      rw [mul_comm]
      exact htr _
    · change Algebra.trace (ZMod p) F (s * (algebraMap (ZMod p) F (2 * n)⁻¹ * s)) =
        if (1 : Fin 2) = 1 then 1 else 0
      rw [mul_left_comm, hs, ← map_mul, trace_algebraMap hF]
      simp only [↓reduceIte]
      field_simp

theorem traceDualOneS_prim (hp : Odd p) (hF : finrank (ZMod p) F = 2) (hn : ¬ IsSquare n)
    (hs : s * s = algebraMap (ZMod p) F n) (i : Fin 2) :
    (traceDualOneS hp hF hn hs).prim i = ![(1 : F), s] i := by
  simp [traceDualOneS, basisOneS_apply]

theorem traceDualOneS_dual (hp : Odd p) (hF : finrank (ZMod p) F = 2) (hn : ¬ IsSquare n)
    (hs : s * s = algebraMap (ZMod p) F n) (i : Fin 2) :
    (traceDualOneS hp hF hn hs).dual i =
      ![algebraMap (ZMod p) F 2⁻¹, algebraMap (ZMod p) F (2 * n)⁻¹ * s] i := by
  simp [traceDualOneS, coe_basisOfLinearIndependentOfCardEqFinrank]

/-- **`GF(p²)` has no self-dual basis over `GF(p)` for odd `p`** (Gottesman, p. 129: "Not all
finite fields have self-dual bases, unfortunately"). If `α₀, α₁` were orthonormal for the trace
form, then for `s² = n` a non-square, the coordinates `c` of `1` and `u` of `s` would satisfy
`|c|² = tr 1 = 2`, `c · u = tr s = 0` and `|u|² = tr s² = 2 n`, so that by the
Brahmagupta-Fibonacci identity `4 n = (c₀ u₁ - c₁ u₀)²` would be a square. -/
theorem not_isSelfDual [Finite F] (hp : Odd p) (hF : finrank (ZMod p) F = 2) {κ : Type*}
    [Finite κ] [DecidableEq κ] (D : TraceDualBasis (ZMod p) F κ) : ¬ D.IsSelfDual := by
  intro hD
  have := Fintype.ofFinite κ
  obtain ⟨n, hn⟩ := exists_not_isSquare hp
  obtain ⟨s, hs⟩ := exists_mul_self_eq_algebraMap hp hF n
  have hcard : Fintype.card κ = 2 := by
    rw [← hF, finrank_eq_card_basis D.prim]
  let e : κ ≃ Fin 2 := Fintype.equivFinOfCardEq hcard
  have htr : ∀ x y : F, Algebra.trace (ZMod p) F (x * y) =
      D.prim.repr x (e.symm 0) * D.prim.repr y (e.symm 0) +
        D.prim.repr x (e.symm 1) * D.prim.repr y (e.symm 1) := fun x y => by
    rw [D.trace_mul_eq_sum, hD, ← e.symm.sum_comp, Fin.sum_univ_two]
  set c₀ := D.prim.repr 1 (e.symm 0)
  set c₁ := D.prim.repr 1 (e.symm 1)
  set u₀ := D.prim.repr s (e.symm 0)
  set u₁ := D.prim.repr s (e.symm 1)
  have E1 : c₀ * c₀ + c₁ * c₁ = 2 := by
    rw [← htr, mul_one, ← map_one (algebraMap (ZMod p) F), trace_algebraMap hF, mul_one]
  have E2 : c₀ * u₀ + c₁ * u₁ = 0 := by
    rw [← htr, one_mul, trace_s hF hn hs]
  have E3 : u₀ * u₀ + u₁ * u₁ = 2 * n := by
    rw [← htr, hs, trace_algebraMap hF]
  have key : 2 * (2 * n) = (c₀ * u₁ - c₁ * u₀) ^ 2 := by
    linear_combination (-(u₀ * u₀ + u₁ * u₁)) * E1 - 2 * E3 + (c₀ * u₀ + c₁ * u₁) * E2
  apply hn
  have h2 := two_ne_zero hp
  refine ⟨(c₀ * u₁ - c₁ * u₀) / 2, ?_⟩
  field_simp
  linear_combination key

end QuadraticExt
