/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Algebraic.LocallyRecoverable
import FTQCLean.Classical.Algebraic.ReedSolomon
import FTQCLean.Classical.Cyclic.QuantumRS

/-!
# Tamo–Barg codes: optimal locally recoverable codes

Tamo and Barg (*A family of optimal locally recoverable codes*, IEEE Trans. Inf. Theory 60
(2014)) build LRCs from a **good polynomial** `g` of degree `r + 1` that is constant on blocks of
size `r + 1` of the evaluation set. For instance, `g = x^{r+1}` is constant on the cosets of the
group of `(r + 1)`-th roots of unity. A message `a = (a_{j,i})_{j < t, i < r}` is encoded as the
evaluations of

  `f_a(x) = ∑_{j < t} ∑_{i < r} a_{j,i} g(x)^j x^i`

at `n` distinct points (`TamoBarg.encode`). Then:

* **Dimension `k = r t`.** The polynomials `g^j x^i` have the distinct degrees `j(r + 1) + i`, so
  `f_a ≠ 0` for `a ≠ 0` (`TamoBarg.poly_ne_zero`). Since `deg f_a ≤ (t - 1)(r + 1) + r - 1 < n`,
  the encoder is injective (`TamoBarg.finrank_code`).
* **Distance** `d ≥ n - (t - 1)(r + 1) - r + 1 = n - k - t + 2` (`TamoBarg.le_hammingNorm`).
* **Locality `r`** (`TamoBarg.hasLocality`). On the block of a point where `g = c`, `f_a` agrees
  with `∑_i (∑_j a_{j,i} c^j) x^i`, of degree `< r`. So the `r` other values of the block
  determine it.

Since `⌈k / r⌉ = t`, the distance meets the Gopalan–Huang–Simitci–Yekhanin bound
`d ≤ n - k - ⌈k / r⌉ + 2` (`LinearCode.lrc_bound`) with equality: Tamo–Barg codes are optimal
(`TamoBarg.optimal`).
-/

open Finset Module Polynomial

namespace TamoBarg

variable {F ι : Type*} [Field F] (α : ι → F) (g : F[X]) {r t : ℕ}

/-- The message polynomial `f_a = ∑_{j, i} a_{j,i} g^j x^i`. -/
noncomputable def poly (a : Fin t → Fin r → F) : F[X] :=
  ∑ p : Fin t × Fin r, C (a p.1 p.2) * (g ^ (p.1 : ℕ) * X ^ (p.2 : ℕ))

/-- The encoder `a ↦ (f_a(α_l))_l`. -/
noncomputable def encode : (Fin t → Fin r → F) →ₗ[F] (ι → F) where
  toFun a l := (poly g a).eval (α l)
  map_add' a b := by
    funext l
    simp only [poly, Pi.add_apply, C_add, add_mul, Finset.sum_add_distrib, eval_add]
  map_smul' c a := by
    funext l
    simp only [poly, Pi.smul_apply, smul_eq_mul, C_mul, mul_assoc, ← Finset.mul_sum, eval_mul,
      eval_C, RingHom.id_apply]

/-- The Tamo–Barg code. -/
noncomputable def code : LinearCode F ι := LinearMap.range (encode (t := t) (r := r) α g)

omit [Field F] in
theorem degree_inj {j j' i i' : ℕ} (hi : i < r + 1) (hi' : i' < r + 1)
    (h : j * (r + 1) + i = j' * (r + 1) + i') : j = j' ∧ i = i' := by
  have h1 : (j * (r + 1) + i) / (r + 1) = j := by
    rw [add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < r + 1), Nat.div_eq_of_lt hi, zero_add]
  have h2 : (j' * (r + 1) + i') / (r + 1) = j' := by
    rw [add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < r + 1), Nat.div_eq_of_lt hi', zero_add]
  have hj : j = j' := by rw [← h1, h, h2]
  subst hj
  exact ⟨rfl, by omega⟩

variable {g}

theorem natDegree_term (hg : g.natDegree = r + 1) {c : F} (hc : c ≠ 0) (j i : ℕ) :
    (C c * (g ^ j * X ^ i)).natDegree = j * (r + 1) + i := by
  have hg0 : g ≠ 0 := fun h => by rw [h, natDegree_zero] at hg; omega
  rw [natDegree_C_mul hc, natDegree_mul (pow_ne_zero _ hg0) (pow_ne_zero _ X_ne_zero),
    natDegree_pow, hg, natDegree_X_pow, mul_comm]

theorem poly_ne_zero (hg : g.natDegree = r + 1) {a : Fin t → Fin r → F} (ha : a ≠ 0) :
    poly g a ≠ 0 := by
  classical
  have hg0 : g ≠ 0 := fun h => by rw [h, natDegree_zero] at hg; omega
  intro h0
  have hdeg := degree_sum_eq_of_disjoint
    (fun p : Fin t × Fin r => C (a p.1 p.2) * (g ^ (p.1 : ℕ) * X ^ (p.2 : ℕ))) univ ?_
  · rw [← poly, h0, degree_zero, eq_comm, Finset.sup_eq_bot_iff] at hdeg
    refine ha (funext fun j => funext fun i => ?_)
    have := hdeg (j, i) (mem_univ _)
    rw [degree_eq_bot, mul_eq_zero, C_eq_zero] at this
    rcases this with h | h
    · exact h
    · exact absurd h (mul_ne_zero (pow_ne_zero _ hg0) (pow_ne_zero _ X_ne_zero))
  · rintro ⟨j, i⟩ ⟨-, hji⟩ ⟨j', i'⟩ ⟨-, hji'⟩ hne heq
    have hc : a j i ≠ 0 := fun h => hji (by simp [h])
    have hc' : a j' i' ≠ 0 := fun h => hji' (by simp [h])
    simp only [Function.comp_apply] at heq
    rw [degree_eq_natDegree hji, degree_eq_natDegree hji', natDegree_term hg hc,
      natDegree_term hg hc', Nat.cast_inj] at heq
    obtain ⟨h1, h2⟩ := degree_inj (by omega) (by omega) heq
    exact hne (Prod.ext (Fin.ext h1) (Fin.ext h2))

theorem natDegree_poly_le (hg : g.natDegree = r + 1) (a : Fin t → Fin r → F) :
    (poly g a).natDegree ≤ (t - 1) * (r + 1) + (r - 1) := by
  refine natDegree_sum_le_of_forall_le _ _ fun p _ => ?_
  by_cases hc : a p.1 p.2 = 0
  · simp [hc]
  · rw [natDegree_term hg hc]
    have h1 : (p.1 : ℕ) ≤ t - 1 := by have := p.1.isLt; omega
    have h2 : (p.2 : ℕ) ≤ r - 1 := by have := p.2.isLt; omega
    have := Nat.mul_le_mul_right (r + 1) h1
    omega

variable [Fintype ι] [DecidableEq F]

/-- **Distance**: a nonzero message gives a word of weight at least
`n - (t - 1)(r + 1) - (r - 1)`. -/
theorem le_hammingNorm (hα : Function.Injective α) (hg : g.natDegree = r + 1)
    {a : Fin t → Fin r → F} (ha : a ≠ 0) :
    Fintype.card ι ≤
      hammingNorm (encode (t := t) (r := r) α g a) + ((t - 1) * (r + 1) + (r - 1)) := by
  have h1 := card_filter_eval_eq_zero_le_natDegree hα (poly_ne_zero hg ha)
  have h2 := card_eq_card_filter_eq_zero_add_hammingNorm (encode (t := t) (r := r) α g a)
  have h3 := natDegree_poly_le hg a
  change Fintype.card ι = #{i | (poly g a).eval (α i) = 0} + _ at h2
  omega

omit [DecidableEq F] in
theorem encode_injective (hα : Function.Injective α) (hg : g.natDegree = r + 1)
    (hn : (t - 1) * (r + 1) + (r - 1) < Fintype.card ι) :
    Function.Injective (encode (t := t) (r := r) α g) := by
  classical
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro a ha
  by_contra ha0
  have h := le_hammingNorm α hα hg ha0
  rw [LinearMap.mem_ker.1 ha, hammingNorm_zero] at h
  omega

omit [DecidableEq F] in
/-- **Dimension** `k = r t`. -/
theorem finrank_code (hα : Function.Injective α) (hg : g.natDegree = r + 1)
    (hn : (t - 1) * (r + 1) + (r - 1) < Fintype.card ι) :
    finrank F (code (t := t) (r := r) α g) = t * r := by
  rw [code, LinearMap.finrank_range_of_inj (encode_injective α hα hg hn)]
  simp [Module.finrank_pi_fintype]

/-- **Locality `r`.** If every block `{l' : g(α_{l'}) = g(α_l)}` has exactly `r + 1` elements,
the Tamo–Barg code has locality `r`, the repair group of `l` being its block. -/
theorem hasLocality (hα : Function.Injective α)
    (hblock : ∀ l, #{l' | g.eval (α l') = g.eval (α l)} = r + 1) :
    LinearCode.HasLocality (code (t := t) (r := r) α g) r := by
  classical
  intro l
  refine ⟨univ.filter fun l' => g.eval (α l') = g.eval (α l), by simp, (hblock l).le, ?_⟩
  rintro _ ⟨a, rfl⟩ hvan
  set cst := g.eval (α l)
  set h : F[X] := ∑ i : Fin r, C (∑ j : Fin t, a j i * cst ^ (j : ℕ)) * X ^ (i : ℕ)
  have hagree : ∀ l' ∈ ({l' | g.eval (α l') = g.eval (α l)} : Finset ι),
      encode (t := t) (r := r) α g a l' = h.eval (α l') := by
    intro l' hl'
    rw [mem_filter] at hl'
    change (poly g a).eval (α l') = _
    simp only [poly, h, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, hl'.2,
      Fintype.sum_prod_type, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hl : l ∈ ({l' | g.eval (α l') = g.eval (α l)} : Finset ι) := by simp
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    have h0 : h = 0 := by simp [h]
    rw [hagree l hl, h0, eval_zero]
  have hdeg : h.natDegree < r := by
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := r - 1) fun i _ => ?_) ?_
    · refine (natDegree_C_mul_le _ _).trans ?_
      rw [natDegree_X_pow]
      have := i.isLt
      omega
    · omega
  have h0 : h = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' h
      ((({l' | g.eval (α l') = g.eval (α l)} : Finset ι).erase l).image α) ?_ ?_
    · intro z hz
      obtain ⟨l', hl', rfl⟩ := mem_image.1 hz
      obtain ⟨hne, hl'B⟩ := mem_erase.1 hl'
      rw [← hagree l' hl'B]
      exact hvan l' hl'B hne
    · rw [card_image_of_injective _ hα, card_erase_of_mem hl, hblock l]
      omega
  rw [hagree l hl, h0, eval_zero]

/-- **Tamo–Barg codes are optimal LRCs.** With `r ≥ 1`, `t ≥ 1` and `n > (t - 1)(r + 1) + r - 1`,
the code has dimension `k = r t` and locality `r`, and its nonzero words have weight at least
`n - k - ⌈k / r⌉ + 2`, which is the largest distance the Gopalan–Huang–Simitci–Yekhanin bound
allows. -/
theorem optimal (hα : Function.Injective α) (hg : g.natDegree = r + 1) (hr : 1 ≤ r)
    (ht : 1 ≤ t) (hn : (t - 1) * (r + 1) + (r - 1) < Fintype.card ι)
    (hblock : ∀ l, #{l' | g.eval (α l') = g.eval (α l)} = r + 1) :
    finrank F (code (t := t) (r := r) α g) = t * r ∧
      LinearCode.HasLocality (code (t := t) (r := r) α g) r ∧
      ∀ x ∈ code (t := t) (r := r) α g, x ≠ 0 →
        Fintype.card ι + 2 ≤ hammingNorm x + t * r + (t * r + r - 1) / r := by
  refine ⟨finrank_code α hα hg hn, hasLocality α hα hblock, ?_⟩
  rintro _ ⟨a, rfl⟩ hx
  have ha : a ≠ 0 := fun h => hx (by rw [h, map_zero])
  have h1 := le_hammingNorm α hα hg ha
  have h2 : (t * r + r - 1) / r = t := by
    have : t * r + r - 1 = (r - 1) + t * r := by omega
    rw [this, Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt (by omega), zero_add]
  rw [h2]
  have h3 : (t - 1) * (r + 1) + t = t * r + t * 1 - (r + 1) + t := by
    rw [Nat.sub_mul, one_mul, Nat.mul_add, mul_one]
  have h4 : (t - 1) * (r + 1) = t * r + t - (r + 1) := by
    rw [Nat.sub_mul, one_mul, Nat.mul_add, mul_one]
  have h5 : r + 1 ≤ t * r + t := by nlinarith
  omega

/-! ### The multiplicative-group instance

Take `ι = F^×`, `α` the inclusion and `g = X^(r+1)`. When `r + 1 ∣ q - 1`, each fibre of
`x ↦ x^(r+1)` on `F^×` is a coset of the `(r+1)`-th roots of unity, so it has exactly `r + 1`
elements. -/

omit [Fintype ι] in
theorem card_fibre_pow [Fintype F] {ζ : F} (hζ : IsPrimitiveRoot ζ (r + 1))
    (l : {x : F // x ≠ 0}) :
    #{l' : {x : F // x ≠ 0} | (X ^ (r + 1) : F[X]).eval l'.val =
      (X ^ (r + 1) : F[X]).eval l.val} = r + 1 := by
  refine (Finset.card_bij (t := nthRootsFinset (r + 1) (1 : F))
    (fun a _ => a.val / l.val) ?_ ?_ ?_).trans hζ.card_nthRootsFinset
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, eval_pow, eval_X] at ha
    rw [mem_nthRootsFinset (by omega : 0 < r + 1), div_pow, ha, div_self (pow_ne_zero _ l.property)]
  · intro a _ b _ h
    exact Subtype.ext ((div_left_inj₀ l.property).1 h)
  · intro z hz
    rw [mem_nthRootsFinset (by omega : 0 < r + 1)] at hz
    have hz0 : z ≠ 0 := by
      rintro rfl
      simp at hz
    refine ⟨⟨z * l.val, mul_ne_zero hz0 l.property⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, eval_pow, eval_X]
      rw [mul_pow, hz, one_mul]
    · simp only
      rw [mul_div_assoc, div_self l.property, mul_one]

omit [Fintype ι] in
/-- **Optimal Tamo–Barg codes over `F^×`.** If `r + 1 ∣ q - 1` then there is a linear code of
length `q - 1`, dimension `t r` and locality `r` meeting the LRC Singleton-type bound. -/
theorem exists_optimal [Fintype F] (hdiv : r + 1 ∣ Fintype.card F - 1) (hr : 1 ≤ r)
    (ht : 1 ≤ t) (hn : (t - 1) * (r + 1) + (r - 1) < Fintype.card F - 1) :
    ∃ C : Submodule F ({x : F // x ≠ 0} → F), finrank F C = t * r ∧
      LinearCode.HasLocality C r ∧
      ∀ x ∈ C, x ≠ 0 →
        Fintype.card F - 1 + 2 ≤ hammingNorm x + t * r + (t * r + r - 1) / r := by
  obtain ⟨ζ, hζ⟩ := CyclicCode.QuantumRS.exists_primitive hdiv
  have hcard : Fintype.card {x : F // x ≠ 0} = Fintype.card F - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hg : (X ^ (r + 1) : F[X]).natDegree = r + 1 := natDegree_X_pow _
  rw [← hcard] at hn ⊢
  exact ⟨_, optimal (t := t) Subtype.val Subtype.val_injective hg hr ht hn
    (card_fibre_pow hζ)⟩

end TamoBarg
