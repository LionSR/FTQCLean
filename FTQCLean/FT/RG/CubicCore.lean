/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.CharP.Two
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# The algebra of Haah's cubic code

The cubic code (Haah, arXiv:1101.1962, code 1) has two qubits at every site of the cubic lattice. In
the polynomial notation of Haah, an `X` error `(u, w)` (a polynomial for each qubit; the exponent
of a monomial is a site) has the syndrome `f u + g w` with respect to the `Z` generators, where
`f = 1 + x + y + z` and `g = 1 + x y + y z + z x`; the `X` stabilizers are `(g r, f r)`.

This file proves the cleaning lemma behind the topological order of the code: an error in a box
whose syndrome lies in the layers `lo ≤ z ≤ hi` can be moved by a stabilizer into the layers
`lo - 1 ≤ z ≤ hi` of the same box (`clean`, `clean3`). It is the polynomial form of the "broom"
argument of Bravyi and Haah (arXiv:1112.3252, Section "Broom algorithm"): the top layer is removed
by the relation `u_h = (x + y) w_h` that the empty layer above forces, the bottom layer by the
coprimality of `1 + x + y` and `1 + x y` in `F₂[x, y]` (`coprime`), and a layer with no syndrome
above or below is trivial because `(1 + x + y)(x + y) + 1 + x y ≠ 0`.

* `clean`: the cleaning in the direction `z`, for polynomials in `z` over `F₂[x, y]`.
* `clean3`: the same in three variables.
-/

namespace CubicCore

section Two

open MvPolynomial

abbrev A : Type := MvPolynomial (Fin 2) (ZMod 2)

theorem two_eq_zero : (2 : A) = 0 := CharTwo.two_eq_zero

/-- `1 + x + y`. -/
noncomputable def pa : A := 1 + X 0 + X 1
/-- `x + y`. -/
noncomputable def pb : A := X 0 + X 1
/-- `1 + x y`. -/
noncomputable def pc : A := 1 + X 0 * X 1

theorem eval_pa : eval (fun _ => 0) pa = 1 := by simp [pa]
theorem eval_pc : eval (fun _ => 0) pc = 1 := by simp [pc]

theorem pa_ne : pa ≠ 0 := fun h => by
  have := eval_pa
  rw [h] at this
  simp at this
theorem pc_ne : pc ≠ 0 := fun h => by
  have := eval_pc
  rw [h] at this
  simp at this
theorem pb_ne : pb ≠ 0 := by
  intro h
  have := congrArg (fun p : A => p.coeff (Finsupp.single (0 : Fin 2) 1)) h
  simp [pb, coeff_X, Finsupp.single_eq_single_iff] at this

theorem coprime {u w : A} (h : pa * u = pc * w) : ∃ s, u = pc * s ∧ w = pa * s := by
  set φ : A →ₐ[ZMod 2] A := aeval ![X 0, 1 + X 0] with hφ
  have hφa : φ pa = 0 := by
    simp only [hφ, pa, map_add, map_one, aeval_X]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (1 + X 0) * two_eq_zero
  have hφc : φ pc ≠ 0 := by
    intro h0
    have := congrArg (eval (fun _ => (0 : ZMod 2))) h0
    simp [hφ, pc] at this
  have hw : φ w = 0 := by
    have := congrArg φ h
    rw [map_mul, map_mul, hφa, zero_mul] at this
    exact (mul_eq_zero.1 this.symm).resolve_left hφc
  set I : Ideal A := Ideal.span {pa}
  have hmk : (Ideal.Quotient.mkₐ (ZMod 2) I).comp φ = Ideal.Quotient.mkₐ (ZMod 2) I := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp [hφ]
    · simp only [AlgHom.comp_apply, hφ, aeval_X, Ideal.Quotient.mkₐ_eq_mk]
      simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact ⟨1, by rw [pa]; linear_combination (-X 1) * two_eq_zero⟩
  have hwI : w ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have := congrArg (fun F => F w) hmk
    simp only [AlgHom.comp_apply, hw, map_zero, Ideal.Quotient.mkₐ_eq_mk] at this
    exact this.symm
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.1 hwI |>.imp fun s hs => hs.symm
  refine ⟨s, ?_, by ring⟩
  have h2 : pa * (u - pc * s) = 0 := by rw [mul_sub, h]; ring
  have := (mul_eq_zero.1 h2).resolve_left pa_ne
  exact sub_eq_zero.1 this


theorem pq_ne : pa * pb + pc ≠ 0 := fun h => by
  have := congrArg (eval (fun _ => (0 : ZMod 2))) h
  simp [pa, pb, pc] at this

/-- The degree bounds in `x` and `y`. -/
def Bd (hx hy : ℕ) (a : A) : Prop := degreeOf 0 a ≤ hx ∧ degreeOf 1 a ≤ hy

theorem Bd_zero {hx hy : ℕ} : Bd hx hy 0 := by simp [Bd, degreeOf_zero]

theorem Bd_add {hx hy : ℕ} {a b : A} (ha : Bd hx hy a) (hb : Bd hx hy b) : Bd hx hy (a + b) :=
  ⟨(degreeOf_add_le _ _ _).trans (max_le ha.1 hb.1),
    (degreeOf_add_le _ _ _).trans (max_le ha.2 hb.2)⟩

theorem Bd_ite {hx hy : ℕ} {p : Prop} [Decidable p] {a : A} (ha : Bd hx hy a) :
    Bd hx hy (if p then a else 0) := by
  split_ifs
  · exact ha
  · exact Bd_zero

theorem deg_le_one (i : Fin 2) {t : A} (ht : t = pa ∨ t = pb ∨ t = pc) : degreeOf i t ≤ 1 := by
  have hX : ∀ j : Fin 2, degreeOf i (X j : A) ≤ 1 := fun j => by
    rw [degreeOf_X]; split_ifs <;> simp
  have h1 : degreeOf i (1 : A) = 0 := by
    rw [← C_1, degreeOf_C]
  rcases ht with rfl | rfl | rfl
  · refine (degreeOf_add_le _ _ _).trans (max_le ((degreeOf_add_le _ _ _).trans
      (max_le (by rw [h1]; omega) (hX 0))) (hX 1))
  · exact (degreeOf_add_le _ _ _).trans (max_le (hX 0) (hX 1))
  · refine (degreeOf_add_le _ _ _).trans (max_le (by rw [h1]; omega) ?_)
    fin_cases i
    · have := degreeOf_mul_le (0 : Fin 2) (X 0 : A) (X 1)
      rw [degreeOf_X, degreeOf_X] at this
      simpa using this
    · have := degreeOf_mul_le (1 : Fin 2) (X 0 : A) (X 1)
      rw [degreeOf_X, degreeOf_X] at this
      simpa using this

theorem one_le_deg (i : Fin 2) {t : A} (ht : t = pa ∨ t = pb ∨ t = pc) : 1 ≤ degreeOf i t := by
  have key : ∀ m : Fin 2 →₀ ℕ, t.coeff m ≠ 0 → 1 ≤ m i → 1 ≤ degreeOf i t := fun m hm hmi =>
    hmi.trans (monomial_le_degreeOf i (mem_support_iff.2 hm))
  rcases ht with rfl | rfl | rfl
  · refine key (Finsupp.single i 1) ?_ (by simp)
    fin_cases i <;> simp [pa, coeff_one, coeff_X, Finsupp.ext_iff]
  · refine key (Finsupp.single i 1) ?_ (by simp)
    fin_cases i <;> simp [pb, coeff_X, Finsupp.single_eq_single_iff]
  · refine key (Finsupp.single 0 1 + Finsupp.single 1 1) ?_ (by fin_cases i <;> simp)
    simp [pc, coeff_one, coeff_X, Finsupp.ext_iff]


theorem deg_mul (i : Fin 2) {t : A} (ht : t = pa ∨ t = pb ∨ t = pc) (s : A) :
    degreeOf i (t * s) = if s = 0 then 0 else 1 + degreeOf i s := by
  split_ifs with h
  · rw [h, mul_zero, degreeOf_zero]
  · have ht0 : t ≠ 0 := by
      rcases ht with rfl | rfl | rfl
      exacts [pa_ne, pb_ne, pc_ne]
    rw [degreeOf_mul_eq ht0 h, le_antisymm (deg_le_one i ht) (one_le_deg i ht)]

theorem Bd_mul {hx hy : ℕ} {t t' : A} (ht : t = pa ∨ t = pb ∨ t = pc)
    (ht' : t' = pa ∨ t' = pb ∨ t' = pc) {s : A} (h : Bd hx hy (t' * s)) : Bd hx hy (t * s) := by
  unfold Bd at h ⊢
  rw [deg_mul 0 ht, deg_mul 1 ht]
  rw [deg_mul 0 ht', deg_mul 1 ht'] at h
  exact h

theorem Bd_of_mul {hx hy : ℕ} {t : A} (ht : t = pa ∨ t = pb ∨ t = pc) {s : A}
    (h : Bd hx hy (t * s)) : Bd hx hy s := by
  unfold Bd at h ⊢
  rw [deg_mul 0 ht, deg_mul 1 ht] at h
  split_ifs at h with hs
  · rw [hs, degreeOf_zero, degreeOf_zero]; omega
  · omega

end Two

open Polynomial

abbrev P : Type := Polynomial A

/-- The generator of the first qubit, as a polynomial in `z` over `F₂[x, y]`: `1 + x + y + z`. -/
noncomputable def fz : P := X + C pa
/-- The generator of the second qubit: `1 + x y + y z + z x`. -/
noncomputable def gz : P := C pb * X + C pc

theorem sig_succ (u w : P) (k : ℕ) : (fz * u + gz * w).coeff (k + 1) =
    u.coeff k + pa * u.coeff (k + 1) + pb * w.coeff k + pc * w.coeff (k + 1) := by
  simp only [fz, gz, add_mul, mul_assoc, coeff_add, coeff_X_mul, coeff_C_mul]
  ring

theorem sig_zero (u w : P) : (fz * u + gz * w).coeff 0 = pa * u.coeff 0 + pc * w.coeff 0 := by
  simp only [fz, gz, add_mul, mul_assoc, coeff_add, coeff_X_mul_zero, coeff_C_mul]
  ring

/-- `p` is supported on the layers `lo ≤ k ≤ hi`, with degrees at most `hx`, `hy` in `x`, `y`. -/
def In (hx hy lo hi : ℕ) (p : P) : Prop :=
  ∀ k, (p.coeff k ≠ 0 → lo ≤ k ∧ k ≤ hi) ∧ Bd hx hy (p.coeff k)

theorem In.zero_of_lt {hx hy lo hi : ℕ} {p : P} (h : In hx hy lo hi p) {k : ℕ} (hk : k < lo) :
    p.coeff k = 0 := by
  by_contra h0
  have := ((h k).1 h0).1
  omega

theorem In.zero_of_gt {hx hy lo hi : ℕ} {p : P} (h : In hx hy lo hi p) {k : ℕ} (hk : hi < k) :
    p.coeff k = 0 := by
  by_contra h0
  have := ((h k).1 h0).2
  omega

theorem In.add {hx hy lo hi : ℕ} {p q : P} (hp : In hx hy lo hi p) (hq : In hx hy lo hi q) :
    In hx hy lo hi (p + q) := fun k => by
  refine ⟨fun h => ?_, by rw [coeff_add]; exact Bd_add (hp k).2 (hq k).2⟩
  rw [coeff_add] at h
  by_cases h1 : p.coeff k = 0
  · rw [h1, zero_add] at h
    exact (hq k).1 h
  · exact (hp k).1 h1

theorem eq_zero_of_In {hx hy lo hi : ℕ} {p : P} (h : In hx hy lo hi p) (hlh : hi < lo) : p = 0 := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_)
  rw [coeff_zero]
  by_contra h0
  have := (h k).1 h0
  omega

theorem coeff_CX (a : A) (n k : ℕ) : (C a * X ^ n : P).coeff k = if k = n then a else 0 :=
  coeff_C_mul_X_pow a n k


theorem eq_of_add {a b : A} (h : a + b = 0) : a = b := by
  linear_combination h - b * two_eq_zero

theorem two_P : (2 : P) = 0 := by
  rw [← map_ofNat (C : A →+* P) 2, two_eq_zero, map_zero]

theorem In.mono {hx hy lo hi lo' hi' : ℕ} {p : P} (h : In hx hy lo' hi' p) (hlo : lo ≤ lo')
    (hhi : hi' ≤ hi) : In hx hy lo hi p := fun k =>
  ⟨fun h0 => by have := (h k).1 h0; omega, (h k).2⟩

theorem In_zero {hx hy lo hi : ℕ} : In hx hy lo hi 0 := fun k =>
  ⟨fun h => absurd (coeff_zero k) h, by rw [coeff_zero]; exact Bd_zero⟩

theorem sig_low {u w : P} {l : ℕ} (hu : ∀ j < l, u.coeff j = 0) (hw : ∀ j < l, w.coeff j = 0) :
    (fz * u + gz * w).coeff l = pa * u.coeff l + pc * w.coeff l := by
  cases l with
  | zero => exact sig_zero u w
  | succ l =>
    rw [sig_succ, hu l (by omega), hw l (by omega)]
    ring

theorem sig_invariant (u w r : P) :
    fz * (u + gz * r) + gz * (w + fz * r) = fz * u + gz * w := by
  linear_combination (fz * gz * r) * two_P

/-- **Removing the top layer.** -/
theorem top {hx hy l h : ℕ} {u w : P} (hu : In hx hy l (h + 1) u) (hw : In hx hy l (h + 1) w)
    (hl : l ≤ h) (hs : (fz * u + gz * w).coeff (h + 2) = 0) :
    ∃ r, In hx hy l (h + 1) r ∧ In hx hy l h (u + gz * r) ∧ In hx hy l h (w + fz * r) := by
  set ω := w.coeff (h + 1) with hω
  have hu2 : u.coeff (h + 2) = 0 := hu.zero_of_gt (by omega)
  have hw2 : w.coeff (h + 2) = 0 := hw.zero_of_gt (by omega)
  rw [sig_succ, hu2, hw2, mul_zero, mul_zero, add_zero, add_zero] at hs
  have hU : u.coeff (h + 1) = pb * ω := eq_of_add hs
  have hBb : Bd hx hy (pb * ω) := hU ▸ (hu (h + 1)).2
  have hBω : Bd hx hy ω := Bd_of_mul (Or.inr (Or.inl rfl)) hBb
  have hBc : Bd hx hy (pc * ω) := Bd_mul (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) hBb
  have hBa : Bd hx hy (pa * ω) := Bd_mul (Or.inl rfl) (Or.inr (Or.inl rfl)) hBb
  have eg : gz * (C ω * X ^ h) = C (pb * ω) * X ^ (h + 1) + C (pc * ω) * X ^ h := by
    simp only [gz, map_mul, pow_succ]; ring
  have ef : fz * (C ω * X ^ h) = C ω * X ^ (h + 1) + C (pa * ω) * X ^ h := by
    simp only [fz, map_mul, pow_succ]; ring
  refine ⟨C ω * X ^ h, fun k => ⟨fun h0 => ?_, ?_⟩, fun k => ⟨fun h0 => ?_, ?_⟩,
    fun k => ⟨fun h0 => ?_, ?_⟩⟩
  · rw [coeff_CX] at h0
    split_ifs at h0 with hk
    · omega
    · exact absurd rfl h0
  · rw [coeff_CX]; exact Bd_ite hBω
  · rw [eg, coeff_add, coeff_add, coeff_CX, coeff_CX] at h0
    by_contra hk
    apply h0
    rcases Nat.lt_or_ge k l with hk' | hk'
    · simp [hu.zero_of_lt hk', show k ≠ h + 1 by omega, show k ≠ h by omega]
    · by_cases hk1 : k = h + 1
      · subst hk1
        simp only [hU, ↓reduceIte, show h + 1 ≠ h by omega]
        linear_combination (pb * ω) * two_eq_zero
      · simp [hu.zero_of_gt (show h + 1 < k by omega), hk1, show k ≠ h by omega]
  · rw [eg, coeff_add, coeff_add, coeff_CX, coeff_CX]
    exact Bd_add (hu k).2 (Bd_add (Bd_ite hBb) (Bd_ite hBc))
  · rw [ef, coeff_add, coeff_add, coeff_CX, coeff_CX] at h0
    by_contra hk
    apply h0
    rcases Nat.lt_or_ge k l with hk' | hk'
    · simp [hw.zero_of_lt hk', show k ≠ h + 1 by omega, show k ≠ h by omega]
    · by_cases hk1 : k = h + 1
      · subst hk1
        simp only [← hω, ↓reduceIte, show h + 1 ≠ h by omega]
        linear_combination ω * two_eq_zero
      · simp [hw.zero_of_gt (show h + 1 < k by omega), hk1, show k ≠ h by omega]
  · rw [ef, coeff_add, coeff_add, coeff_CX, coeff_CX]
    exact Bd_add (hw k).2 (Bd_add (Bd_ite hBω) (Bd_ite hBa))

/-- **Removing the bottom layer.** -/
theorem bot {hx hy l h : ℕ} {u w : P} (hu : In hx hy l h u) (hw : In hx hy l h w)
    (hl : l < h) (hs : (fz * u + gz * w).coeff l = 0) :
    ∃ r, In hx hy l h r ∧ In hx hy (l + 1) h (u + gz * r) ∧ In hx hy (l + 1) h (w + fz * r) := by
  rw [sig_low (fun j hj => hu.zero_of_lt hj) (fun j hj => hw.zero_of_lt hj)] at hs
  obtain ⟨s, hus, hws⟩ := coprime (eq_of_add hs)
  have hBa : Bd hx hy (pa * s) := hws ▸ (hw l).2
  have hBs : Bd hx hy s := Bd_of_mul (Or.inl rfl) hBa
  have hBc : Bd hx hy (pc * s) := Bd_mul (Or.inr (Or.inr rfl)) (Or.inl rfl) hBa
  have hBb : Bd hx hy (pb * s) := Bd_mul (Or.inr (Or.inl rfl)) (Or.inl rfl) hBa
  have eg : gz * (C s * X ^ l) = C (pb * s) * X ^ (l + 1) + C (pc * s) * X ^ l := by
    simp only [gz, map_mul, pow_succ]; ring
  have ef : fz * (C s * X ^ l) = C s * X ^ (l + 1) + C (pa * s) * X ^ l := by
    simp only [fz, map_mul, pow_succ]; ring
  refine ⟨C s * X ^ l, fun k => ⟨fun h0 => ?_, ?_⟩, fun k => ⟨fun h0 => ?_, ?_⟩,
    fun k => ⟨fun h0 => ?_, ?_⟩⟩
  · rw [coeff_CX] at h0
    split_ifs at h0 with hk
    · omega
    · exact absurd rfl h0
  · rw [coeff_CX]; exact Bd_ite hBs
  · rw [eg, coeff_add, coeff_add, coeff_CX, coeff_CX] at h0
    by_contra hk
    apply h0
    by_cases hkl : k = l
    · subst hkl
      simp only [hus, ↓reduceIte, show k ≠ k + 1 by omega]
      linear_combination (pc * s) * two_eq_zero
    · rcases Nat.lt_or_ge k l with hk' | hk'
      · simp [hu.zero_of_lt hk', show k ≠ l + 1 by omega, hkl]
      · simp [hu.zero_of_gt (show h < k by omega), show k ≠ l + 1 by omega, hkl]
  · rw [eg, coeff_add, coeff_add, coeff_CX, coeff_CX]
    exact Bd_add (hu k).2 (Bd_add (Bd_ite hBb) (Bd_ite hBc))
  · rw [ef, coeff_add, coeff_add, coeff_CX, coeff_CX] at h0
    by_contra hk
    apply h0
    by_cases hkl : k = l
    · subst hkl
      simp only [hws, ↓reduceIte, show k ≠ k + 1 by omega]
      linear_combination (pa * s) * two_eq_zero
    · rcases Nat.lt_or_ge k l with hk' | hk'
      · simp [hw.zero_of_lt hk', show k ≠ l + 1 by omega, hkl]
      · simp [hw.zero_of_gt (show h < k by omega), show k ≠ l + 1 by omega, hkl]
  · rw [ef, coeff_add, coeff_add, coeff_CX, coeff_CX]
    exact Bd_add (hw k).2 (Bd_add (Bd_ite hBs) (Bd_ite hBa))

/-- **A single layer without syndrome above and below is trivial.** -/
theorem single {hx hy l : ℕ} {u w : P} (hu : In hx hy l l u) (hw : In hx hy l l w)
    (h0 : (fz * u + gz * w).coeff l = 0) (h1 : (fz * u + gz * w).coeff (l + 1) = 0) :
    u = 0 ∧ w = 0 := by
  rw [sig_low (fun j hj => hu.zero_of_lt hj) (fun j hj => hw.zero_of_lt hj)] at h0
  rw [sig_succ, hu.zero_of_gt (k := l + 1) (by omega), hw.zero_of_gt (k := l + 1) (by omega),
    mul_zero, mul_zero, add_zero, add_zero] at h1
  have hU := eq_of_add h1
  rw [hU] at h0
  have hW : w.coeff l = 0 := by
    have : (pa * pb + pc) * w.coeff l = 0 := by linear_combination h0
    exact (mul_eq_zero.1 this).resolve_left pq_ne
  rw [hW, mul_zero] at hU
  have key : ∀ {p : P}, In hx hy l l p → p.coeff l = 0 → p = 0 := fun {p} hp hpl => by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_)
    rw [coeff_zero]
    by_cases hk : k = l
    · rw [hk]; exact hpl
    · by_contra hne
      have := (hp k).1 hne
      omega
  exact ⟨key hu hU, key hw hW⟩


/-- **Cleaning in the direction `z`.** If `u, w` live on the layers `l, …, h` and their syndrome
`f u + g w` lives on the layers `lo, …, hi`, a stabilizer `(g r, f r)` moves them onto the layers
`lo - 1, …, hi`, without leaving the layers `l, …, h` or growing in `x` and `y`. -/
theorem clean (hx hy lo hi : ℕ) : ∀ n l h (u w : P), h + 1 ≤ l + n → In hx hy l h u →
    In hx hy l h w → (∀ k, (k < lo ∨ hi < k) → (fz * u + gz * w).coeff k = 0) →
    ∃ r, In hx hy l h r ∧ In hx hy l h (u + gz * r) ∧ In hx hy l h (w + fz * r) ∧
      In hx hy (lo - 1) hi (u + gz * r) ∧ In hx hy (lo - 1) hi (w + fz * r) := by
  intro n
  induction n with
  | zero =>
    intro l h u w hn hu hw _
    rw [eq_zero_of_In hu (by omega), eq_zero_of_In hw (by omega)]
    exact ⟨0, In_zero, by simp [In_zero], by simp [In_zero], by simp [In_zero], by simp [In_zero]⟩
  | succ n ih =>
    intro l h u w hn hu hw hs
    have triv : u = 0 → w = 0 → ∃ r, In hx hy l h r ∧ In hx hy l h (u + gz * r) ∧
        In hx hy l h (w + fz * r) ∧ In hx hy (lo - 1) hi (u + gz * r) ∧
        In hx hy (lo - 1) hi (w + fz * r) := fun h1 h2 => by
      subst h1 h2
      exact ⟨0, In_zero, by simp [In_zero], by simp [In_zero], by simp [In_zero], by simp [In_zero]⟩
    have step : ∀ l' h' (r1 : P), l ≤ l' → h' ≤ h → h' + 1 ≤ l' + n → In hx hy l h r1 →
        In hx hy l' h' (u + gz * r1) → In hx hy l' h' (w + fz * r1) →
        ∃ r, In hx hy l h r ∧ In hx hy l h (u + gz * r) ∧ In hx hy l h (w + fz * r) ∧
          In hx hy (lo - 1) hi (u + gz * r) ∧ In hx hy (lo - 1) hi (w + fz * r) := by
      intro l' h' r1 hl' hh' hn' hr1 hu1 hw1
      obtain ⟨r2, hr2, hu2, hw2, hu3, hw3⟩ := ih l' h' _ _ hn' hu1 hw1 (by
        rw [sig_invariant]; exact hs)
      refine ⟨r1 + r2, hr1.add (hr2.mono hl' hh'), ?_, ?_, ?_, ?_⟩
      · rw [mul_add, ← add_assoc]; exact hu2.mono hl' hh'
      · rw [mul_add, ← add_assoc]; exact hw2.mono hl' hh'
      · rw [mul_add, ← add_assoc]; exact hu3
      · rw [mul_add, ← add_assoc]; exact hw3
    by_cases hlh : h < l
    · exact triv (eq_zero_of_In hu hlh) (eq_zero_of_In hw hlh)
    by_cases hhi : hi < h
    · by_cases hl : l < h
      · obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
        obtain ⟨r1, hr1, hu1, hw1⟩ := top hu hw (by omega) (hs _ (Or.inr (by omega)))
        exact step l h' r1 le_rfl (by omega) (by omega) hr1 hu1 hw1
      · have hlh' : l = h := by omega
        subst hlh'
        obtain ⟨h1, h2⟩ := single hu hw (hs _ (Or.inr hhi)) (hs _ (Or.inr (by omega)))
        exact triv h1 h2
    by_cases hlo : l + 1 < lo
    · by_cases hl : l < h
      · obtain ⟨r1, hr1, hu1, hw1⟩ := bot hu hw hl (hs _ (Or.inl (by omega)))
        exact step (l + 1) h r1 (by omega) le_rfl (by omega) hr1 hu1 hw1
      · have hlh' : l = h := by omega
        subst hlh'
        obtain ⟨h1, h2⟩ := single hu hw (hs _ (Or.inl (by omega))) (hs _ (Or.inl (by omega)))
        exact triv h1 h2
    · refine ⟨0, In_zero, by simpa using hu, by simpa using hw, ?_, ?_⟩
      · simpa using hu.mono (by omega) (by omega)
      · simpa using hw.mono (by omega) (by omega)


section Three

/-- Polynomials in `x, y, z` over `F₂`; the exponent of a monomial is a site of the lattice. -/
abbrev B : Type := MvPolynomial (Fin 3) (ZMod 2)

/-- `1 + x + y + z`: the syndrome of an `X` error on the first qubit. -/
noncomputable def f3 : B := 1 + MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2

/-- `1 + x y + y z + z x`: the syndrome of an `X` error on the second qubit. -/
noncomputable def g3 : B := 1 + MvPolynomial.X 0 * MvPolynomial.X 1 +
  MvPolynomial.X 1 * MvPolynomial.X 2 + MvPolynomial.X 0 * MvPolynomial.X 2

theorem f3_coeff (m : Fin 3 →₀ ℕ) :
    f3.coeff m = if (∀ j, m j ≤ 1) ∧ ∑ j, m j ≤ 1 then 1 else 0 := by
  simp only [f3, Fin.isValue, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
    MvPolynomial.coeff_one, Finsupp.ext_iff, Finsupp.coe_zero, Pi.zero_apply, Fin.forall_fin_succ,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, IsEmpty.forall_iff, and_true, MvPolynomial.coeff_X,
    Finsupp.single_apply, ↓reduceIte, zero_ne_one, Fin.reduceEq, one_ne_zero, Fin.sum_univ_three]
  generalize m 0 = a, m 1 = b, m 2 = c
  split_ifs <;> first | (exfalso; omega) | rfl

theorem g3_coeff (m : Fin 3 →₀ ℕ) :
    g3.coeff m = if (∀ j, m j ≤ 1) ∧ Even (∑ j, m j) then 1 else 0 := by
  simp only [g3, Fin.isValue, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
    MvPolynomial.coeff_one, Finsupp.ext_iff, Finsupp.coe_zero, Pi.zero_apply, Fin.forall_fin_succ,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, IsEmpty.forall_iff, and_true,
    MvPolynomial.coeff_X_mul', Finsupp.mem_support_iff, ne_eq, MvPolynomial.coeff_X,
    Finsupp.single_apply, Finsupp.coe_tsub, Pi.sub_apply, one_ne_zero, ↓reduceIte, zero_ne_one,
    tsub_zero, Fin.reduceEq, ite_not, Fin.sum_univ_three, Nat.even_iff]
  generalize m 0 = a, m 1 = b, m 2 = c
  split_ifs <;> first | (exfalso; omega) | rfl

/-- Peeling off `z`. -/
noncomputable abbrev E : B ≃ₐ[ZMod 2] P := MvPolynomial.finSuccEquiv (ZMod 2) 2

theorem E_f3 : E f3 = fz := by
  have h1 : (MvPolynomial.X 1 : B) = MvPolynomial.X (0 : Fin 2).succ := rfl
  have h2 : (MvPolynomial.X 2 : B) = MvPolynomial.X (1 : Fin 2).succ := rfl
  simp only [f3, fz, pa, map_add, map_one, h1, h2, MvPolynomial.finSuccEquiv_X_zero,
    MvPolynomial.finSuccEquiv_X_succ]
  ring

theorem E_g3 : E g3 = gz := by
  have h1 : (MvPolynomial.X 1 : B) = MvPolynomial.X (0 : Fin 2).succ := rfl
  have h2 : (MvPolynomial.X 2 : B) = MvPolynomial.X (1 : Fin 2).succ := rfl
  simp only [g3, gz, pb, pc, map_add, map_one, map_mul, h1, h2,
    MvPolynomial.finSuccEquiv_X_zero, MvPolynomial.finSuccEquiv_X_succ]
  ring

theorem E_coeff (u : B) (k : ℕ) (m : Fin 2 →₀ ℕ) :
    ((E u).coeff k).coeff m = u.coeff (Finsupp.cons k m) :=
  MvPolynomial.finSuccEquiv_coeff_coeff m u k

/-- The support of `u` in the box `lo ≤ n₀ ≤ hi`, `n₁ ≤ hx`, `n₂ ≤ hy`. -/
def Box (hx hy lo hi : ℕ) (u : B) : Prop :=
  ∀ n, u.coeff n ≠ 0 → lo ≤ n 0 ∧ n 0 ≤ hi ∧ n 1 ≤ hx ∧ n 2 ≤ hy

theorem In_iff {hx hy lo hi : ℕ} {u : B} : In hx hy lo hi (E u) ↔ Box hx hy lo hi u := by
  constructor
  · intro h n hn
    have e : Finsupp.cons (n 0) (Finsupp.tail n) = n := Finsupp.cons_tail n
    rw [← e, ← E_coeff] at hn
    have hk : (E u).coeff (n 0) ≠ 0 := fun h0 => hn (by rw [h0]; rfl)
    have hm := MvPolynomial.mem_support_iff.2 hn
    obtain ⟨h1, h2⟩ := (h (n 0)).1 hk
    exact ⟨h1, h2, (MvPolynomial.monomial_le_degreeOf 0 hm).trans (h (n 0)).2.1,
      (MvPolynomial.monomial_le_degreeOf 1 hm).trans (h (n 0)).2.2⟩
  · intro h k
    refine ⟨fun hk => ?_, ?_, ?_⟩
    · obtain ⟨m, hm⟩ : ∃ m, ((E u).coeff k).coeff m ≠ 0 := by
        by_contra hc
        simp only [not_exists, not_not] at hc
        exact hk (MvPolynomial.ext _ _ fun m => by simpa using hc m)
      rw [E_coeff] at hm
      have := h _ hm
      simpa using ⟨this.1, this.2.1⟩
    · refine MvPolynomial.degreeOf_le_iff.2 fun m hm => ?_
      rw [MvPolynomial.mem_support_iff, E_coeff] at hm
      exact (h _ hm).2.2.1
    · refine MvPolynomial.degreeOf_le_iff.2 fun m hm => ?_
      rw [MvPolynomial.mem_support_iff, E_coeff] at hm
      exact (h _ hm).2.2.2

/-- **Cleaning in the direction `z`, in three variables.** -/
theorem clean3 {hx hy hz lo hi : ℕ} {u w : B} (hu : Box hx hy 0 hz u) (hw : Box hx hy 0 hz w)
    (hs : ∀ n, (n 0 < lo ∨ hi < n 0) → (f3 * u + g3 * w).coeff n = 0) :
    ∃ r, Box hx hy 0 hz r ∧ Box hx hy 0 hz (u + g3 * r) ∧ Box hx hy 0 hz (w + f3 * r) ∧
      Box hx hy (lo - 1) hi (u + g3 * r) ∧ Box hx hy (lo - 1) hi (w + f3 * r) := by
  obtain ⟨r, h1, h2, h3, h4, h5⟩ := clean hx hy lo hi (hz + 1) 0 hz (E u) (E w) (by omega)
    (In_iff.2 hu) (In_iff.2 hw) (fun k hk => by
      rw [← E_f3, ← E_g3, ← map_mul, ← map_mul, ← map_add]
      refine MvPolynomial.ext _ _ fun m => ?_
      rw [E_coeff]
      simpa using hs _ (by simpa using hk))
  refine ⟨E.symm r, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← In_iff]; simpa using h1
  · rw [← In_iff]; simpa [E_g3] using h2
  · rw [← In_iff]; simpa [E_f3] using h3
  · rw [← In_iff]; simpa [E_g3] using h4
  · rw [← In_iff]; simpa [E_f3] using h5

end Three

end CubicCore
