/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.Kloosterman
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.FieldTheory.Finite.Basic

/-!
# Exponential sums over circles in a finite plane

Let `F` be a finite field of odd characteristic with `q` elements. The circle
`C(n) = {(X, Y) : X² + Y² = n}`, `n ≠ 0`, has `q - 1` points if `-1` is a square in `F` and
`q + 1` points otherwise. The circle `C(1)` acts on `C(n)` by rotations
`(X, Y) ↦ (h₁ X - h₂ Y, h₂ X + h₁ Y)`, and the rotations move a nonzero frequency `c ∈ F²` along
an orbit of `#C(1)` frequencies with the same exponential sum. Together with the energy bound
`E(C(n)) ≤ 3 #C(n)²` (a nonzero sum of two points of the circle determines them), Kloosterman's
fourth-moment argument gives `|∑_{v ∈ C(n)} ψ (c · v)|⁴ ≤ 3 q² #C(n)` for every nontrivial
additive character `ψ` of `F` and every `c ≠ 0`. Both the split and the inert case are covered by
the same argument, without identifying `C(1)` with a multiplicative group.

These are the local exponential sums of the norm equation `|u|² + |t|² = 2^k` over `ℤ[ω]`
(Gottesman, Theorem 15.2 (i); see `docs/paper-gaps/thm15_2_clause_i.tex`).

## Main statements

* `Kloosterman.card_circle_of_isSquare`, `Kloosterman.card_circle_of_not_isSquare`: the number
  of points of `C(n)`.
* `Kloosterman.addEnergy_circle_le`: `E(C(n)) ≤ 3 #C(n)²`.
* `Kloosterman.norm_expSum_circle_pow_four_le`: the fourth-power bound for the exponential sum.
-/

namespace Kloosterman

open Finset

section Orbit

variable {A : Type*} [CommRing A] [Fintype A] [DecidableEq A]

/-- **Orbit bound**: if `f` sends `H` injectively to frequencies whose exponential sums have the
same absolute value as the sum at `c`, then `#H · |S(c)|⁴ ≤ #A · E(T)`. -/
theorem card_mul_norm_expSum_pow_four_le_of_injOn {ψ : AddChar A ℂ} (hψ : ψ.IsPrimitive)
    (T : Finset A) {ι : Type*} {H : Finset ι} {f : ι → A} (hf : Set.InjOn f H) {c : A}
    (hS : ∀ h ∈ H, ‖expSum ψ T (f h)‖ = ‖expSum ψ T c‖) :
    (H.card : ℝ) * ‖expSum ψ T c‖ ^ 4 ≤ Fintype.card A * (T.addEnergy T : ℝ) := by
  rw [← sum_norm_expSum_pow_four hψ T]
  calc (H.card : ℝ) * ‖expSum ψ T c‖ ^ 4 = ∑ h ∈ H, ‖expSum ψ T (f h)‖ ^ 4 := by
        rw [Finset.sum_congr rfl fun h hh => by rw [hS h hh], Finset.sum_const, nsmul_eq_mul]
    _ = ∑ x ∈ H.image f, ‖expSum ψ T x‖ ^ 4 :=
        (Finset.sum_image (f := fun x => ‖expSum ψ T x‖ ^ 4) hf).symm
    _ ≤ ∑ x, ‖expSum ψ T x‖ ^ 4 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity

end Orbit

section Circle

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The circle `X² + Y² = n` in `F²`. -/
def circle (n : F) : Finset (F × F) :=
  univ.filter fun v => v.1 ^ 2 + v.2 ^ 2 = n

theorem mem_circle {n : F} {v : F × F} : v ∈ circle n ↔ v.1 ^ 2 + v.2 ^ 2 = n := by
  simp [circle]

/-- The rotation of `v` by `h`: the product `(h₁ + i h₂)(v₁ + i v₂)` in coordinates. -/
def rot (h v : F × F) : F × F :=
  (h.1 * v.1 - h.2 * v.2, h.2 * v.1 + h.1 * v.2)

omit [Fintype F] [DecidableEq F] in
theorem rot_sq_add_sq (h v : F × F) :
    (rot h v).1 ^ 2 + (rot h v).2 ^ 2 = (h.1 ^ 2 + h.2 ^ 2) * (v.1 ^ 2 + v.2 ^ 2) := by
  simp only [rot]
  ring

theorem rot_mem_circle {m n : F} {h v : F × F} (hh : h ∈ circle m) (hv : v ∈ circle n) :
    rot h v ∈ circle (m * n) := by
  rw [mem_circle] at hh hv ⊢
  rw [rot_sq_add_sq, hh, hv]

omit [Fintype F] [DecidableEq F] in
/-- Rotating back by the conjugate `(h₁, -h₂)` of a point of the unit circle. -/
theorem rot_rot_conj {h : F × F} (hh : h.1 ^ 2 + h.2 ^ 2 = 1) (v : F × F) :
    rot h (rot (h.1, -h.2) v) = v := by
  ext
  · simp only [rot]
    linear_combination v.1 * hh
  · simp only [rot]
    linear_combination v.2 * hh

omit [Fintype F] [DecidableEq F] in
/-- A vector orthogonal to a nonzero `σ ∈ F²` is a multiple of `(-σ₂, σ₁)`. -/
theorem exists_eq_of_orthogonal {σ x : F × F} (hσ : σ ≠ 0) (h : σ.1 * x.1 + σ.2 * x.2 = 0) :
    ∃ t : F, x.1 = -(t * σ.2) ∧ x.2 = t * σ.1 := by
  by_cases h1 : σ.1 = 0
  · have h2 : σ.2 ≠ 0 := fun h2 => hσ (Prod.ext h1 h2)
    refine ⟨-x.1 / σ.2, by field_simp, ?_⟩
    rw [h1, zero_mul, zero_add] at h
    rw [h1, mul_zero]
    exact (mul_eq_zero.1 h).resolve_left h2
  · refine ⟨x.2 / σ.1, ?_, by field_simp⟩
    field_simp
    linear_combination h

/-- **Energy of a circle**: a nonzero sum of two points of `C(n)`, `n ≠ 0`, determines them, so
`E(C(n)) ≤ 3 #C(n)²`. -/
theorem addEnergy_circle_le (h2 : (2 : F) ≠ 0) {n : F} (hn : n ≠ 0) :
    (circle n).addEnergy (circle n) ≤ 3 * (circle n).card ^ 2 := by
  refine addEnergy_le_three_mul_card_sq _ ?_
  intro a ha b hb c hc d hd hs h0
  rw [mem_circle] at ha hb hc hd
  obtain rfl : d = a + b - c := by rw [hs]; abel
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at hd
  -- `σ = a + b`, `z = c - a`, `w = a - b`
  have hσz : (a + b).1 * (c - a).1 + (a + b).2 * (c - a).2 = 0 := by
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]
    have : (2 : F) * ((a.1 + b.1) * (c.1 - a.1) + (a.2 + b.2) * (c.2 - a.2)) = 0 := by
      linear_combination hc - ha - hd + hb
    exact (mul_eq_zero.1 this).resolve_left h2
  have hσw : (a + b).1 * (a - b).1 + (a + b).2 * (a - b).2 = 0 := by
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]
    linear_combination ha - hb
  obtain ⟨t, ht1, ht2⟩ := exists_eq_of_orthogonal h0 hσz
  obtain ⟨r, hr1, hr2⟩ := exists_eq_of_orthogonal h0 hσw
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at ht1 ht2 hr1 hr2
  set Q := (a.1 + b.1) ^ 2 + (a.2 + b.2) ^ 2
  have hQ : Q * (1 + r ^ 2) = 4 * n := by
    have e1 : a.1 = ((a.1 + b.1) + (a.1 - b.1)) / 2 := by field_simp; ring
    have e2 : a.2 = ((a.2 + b.2) + (a.2 - b.2)) / 2 := by field_simp; ring
    rw [← ha, e1, e2, hr1, hr2]
    field_simp
    ring
  have hQ0 : Q ≠ 0 := by
    rintro h
    rw [h, zero_mul] at hQ
    exact hn ((mul_eq_zero.1 hQ.symm).resolve_left (by
      have : (4 : F) = 2 * 2 := by norm_num
      rw [this]
      exact mul_ne_zero h2 h2))
  have hkey : t * (t + r) * Q = 0 := by
    have : (2 : F) * (t * (t + r) * Q) = 0 := by
      have e : (c.1 - a.1) ^ 2 + (c.2 - a.2) ^ 2 + (a.1 - b.1) * (c.1 - a.1) +
          (a.2 - b.2) * (c.2 - a.2) = t * (t + r) * Q := by
        rw [ht1, ht2, hr1, hr2]
        ring
      rw [← e]
      linear_combination hc - ha + hd - hb
    exact (mul_eq_zero.1 this).resolve_left h2
  rcases mul_eq_zero.1 ((mul_eq_zero.1 hkey).resolve_right hQ0) with ht | ht
  · rw [ht] at ht1 ht2
    left
    refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
    · linear_combination ht1
    · linear_combination ht2
    · simp only [Prod.fst_sub, Prod.fst_add]
      linear_combination -ht1
    · simp only [Prod.snd_sub, Prod.snd_add]
      linear_combination -ht2
  · have htr : t = -r := by linear_combination ht
    rw [htr] at ht1 ht2
    right
    refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
    · linear_combination ht1 + hr1
    · linear_combination ht2 + hr2
    · simp only [Prod.fst_sub, Prod.fst_add]
      linear_combination -ht1 - hr1
    · simp only [Prod.snd_sub, Prod.snd_add]
      linear_combination -ht2 - hr2

/-- If `-1 = i²`, the circle `C(n)`, `n ≠ 0`, is the hyperbola `a b = n` and has `q - 1`
points. -/
theorem card_circle_of_isSquare (h2 : (2 : F) ≠ 0) (hi : IsSquare (-1 : F)) {n : F}
    (hn : n ≠ 0) : (circle n).card = Fintype.card F - 1 := by
  obtain ⟨i, hi⟩ := hi
  have hi0 : i ≠ 0 := by
    rintro rfl
    simp at hi
  have hhyp : (circle n).card = (univ.filter fun v : F × F => v.1 * v.2 = n).card := by
    refine card_nbij' (fun v => (v.1 + i * v.2, v.1 - i * v.2))
      (fun w => ((w.1 + w.2) / 2, (w.1 - w.2) / (2 * i))) ?_ ?_ ?_ ?_
    · intro v hv
      have hv' : v.1 ^ 2 + v.2 ^ 2 = n := mem_circle.1 (mem_coe.1 hv)
      refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
      linear_combination hv' + v.2 ^ 2 * hi
    · intro w hw
      have hw' : w.1 * w.2 = n := (mem_filter.1 (mem_coe.1 hw)).2
      refine mem_coe.2 (mem_circle.2 ?_)
      have hi2 : i ^ 2 = -1 := by rw [sq, ← hi]
      rw [div_pow, div_pow, mul_pow, hi2, ← hw']
      field_simp
      ring
    · intro v _
      ext
      · change (v.1 + i * v.2 + (v.1 - i * v.2)) / 2 = v.1
        field_simp
        ring
      · change (v.1 + i * v.2 - (v.1 - i * v.2)) / (2 * i) = v.2
        field_simp
        ring
    · intro w _
      ext
      · change (w.1 + w.2) / 2 + i * ((w.1 - w.2) / (2 * i)) = w.1
        field_simp
        ring
      · change (w.1 + w.2) / 2 - i * ((w.1 - w.2) / (2 * i)) = w.2
        field_simp
        ring
  rw [hhyp, ← card_univ, ← card_erase_of_mem (mem_univ (0 : F))]
  refine card_nbij' (fun v => v.1) (fun a => (a, n / a)) ?_ ?_ ?_ ?_
  · intro v hv
    have hv' : v.1 * v.2 = n := (mem_filter.1 (mem_coe.1 hv)).2
    refine mem_coe.2 (mem_erase.2 ⟨fun h => hn ?_, mem_univ _⟩)
    rw [← hv', show v.1 = 0 from h, zero_mul]
  · intro a ha
    have ha' : a ≠ 0 := (mem_erase.1 (mem_coe.1 ha)).1
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
    change a * (n / a) = n
    field_simp
  · intro v hv
    have hv' : v.1 * v.2 = n := (mem_filter.1 (mem_coe.1 hv)).2
    have h1 : v.1 ≠ 0 := fun h => hn (by rw [← hv', h, zero_mul])
    ext
    · rfl
    · change n / v.1 = v.2
      rw [div_eq_iff h1, ← hv', mul_comm]
  · intro a _
    rfl

omit [Fintype F] [DecidableEq F] in
/-- If `-1` is not a square, `X² + Y² = 0` only at the origin. -/
theorem sq_add_sq_eq_zero_iff (hi : ¬IsSquare (-1 : F)) {X Y : F} :
    X ^ 2 + Y ^ 2 = 0 ↔ X = 0 ∧ Y = 0 := by
  constructor
  · intro h
    by_cases hY : Y = 0
    · subst hY
      simpa using h
    · exact absurd ⟨X / Y, by field_simp; linear_combination -h⟩ hi
  · rintro ⟨rfl, rfl⟩
    ring

/-- All circles `C(n)`, `n ≠ 0`, have the same number of points: by the identity
`(a² + b²)(X² + Y²) = (a X - b Y)² + (a Y + b X)²`, rotation by a point `(a, b)` of `C(n)`
(which exists, since `X² = n - Y²` has a solution in odd characteristic) is a bijection
`C(1) → C(n)`. -/
theorem card_circle_eq_card_circle_one (h2 : (2 : F) ≠ 0) {n : F} (hn : n ≠ 0) :
    (circle n).card = (circle (1 : F)).card := by
  have hodd : Fintype.card F % 2 = 1 := by
    have : ringChar F ≠ 2 := fun h => h2 (by
      have := (ringChar.spec F 2).2 (h ▸ dvd_rfl)
      exact_mod_cast this)
    have := (FiniteField.even_card_iff_char_two (F := F)).not.1 this
    omega
  obtain ⟨a, b, hab⟩ := FiniteField.exists_root_sum_quadratic (Polynomial.degree_X_pow 2)
    (Polynomial.degree_X_pow_sub_C two_pos n) hodd
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub,
    Polynomial.eval_C] at hab
  have hab' : (a, b) ∈ circle n := mem_circle.2 (by linear_combination hab)
  refine card_nbij' (fun v => rot (a / n, -b / n) v) (fun v => rot (a, b) v) ?_ ?_ ?_ ?_
  · intro v hv
    have hv' := mem_circle.1 (mem_coe.1 hv)
    refine mem_coe.2 (mem_circle.2 ?_)
    rw [rot_sq_add_sq, hv']
    field_simp
    linear_combination hab
  · intro v hv
    refine mem_coe.2 ?_
    simpa using rot_mem_circle hab' (mem_coe.1 hv)
  · intro v _
    ext
    · simp only [rot]
      field_simp
      linear_combination v.1 * hab
    · simp only [rot]
      field_simp
      linear_combination v.2 * hab
  · intro v _
    ext
    · simp only [rot]
      field_simp
      linear_combination v.1 * hab
    · simp only [rot]
      field_simp
      linear_combination v.2 * hab

/-- If `-1` is not a square, every circle `C(n)`, `n ≠ 0`, has `q + 1` points. -/
theorem card_circle_of_not_isSquare (h2 : (2 : F) ≠ 0) (hi : ¬IsSquare (-1 : F)) {n : F}
    (hn : n ≠ 0) : (circle n).card = Fintype.card F + 1 := by
  have h0 : (circle (0 : F)).card = 1 := by
    rw [card_eq_one]
    refine ⟨(0, 0), ?_⟩
    ext v
    simp only [mem_circle, mem_singleton, sq_add_sq_eq_zero_iff hi, Prod.ext_iff]
  have htot : Fintype.card F * Fintype.card F =
      (circle (0 : F)).card + (Fintype.card F - 1) * (circle (1 : F)).card := by
    have h := card_eq_sum_card_fiberwise (s := (univ : Finset (F × F))) (t := univ)
      (f := fun v : F × F => v.1 ^ 2 + v.2 ^ 2) (fun _ _ => mem_univ _)
    rw [card_univ, Fintype.card_prod] at h
    rw [h, ← add_sum_erase _ _ (mem_univ (0 : F))]
    congr 1
    refine (sum_congr rfl fun c hc => card_circle_eq_card_circle_one h2
      (ne_of_mem_erase hc)).trans ?_
    rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, smul_eq_mul]
  rw [h0] at htot
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  rw [card_circle_eq_card_circle_one h2 hn]
  have : (Fintype.card F - 1) * (circle (1 : F)).card =
      (Fintype.card F - 1) * (Fintype.card F + 1) := by
    obtain ⟨m, hm⟩ : ∃ m, Fintype.card F = m + 2 := ⟨_, (Nat.sub_add_cancel hq).symm⟩
    have e : m + 2 - 1 = m + 1 := by omega
    rw [hm, e] at htot ⊢
    nlinarith
  exact Nat.eq_of_mul_eq_mul_left (by omega) this

theorem card_circle_le (h2 : (2 : F) ≠ 0) {n : F} (hn : n ≠ 0) :
    (circle n).card ≤ Fintype.card F + 1 := by
  by_cases hi : IsSquare (-1 : F)
  · rw [card_circle_of_isSquare h2 hi hn]
    omega
  · rw [card_circle_of_not_isSquare h2 hi hn]

/-- Rotating the frequency by a point of the unit circle does not change the exponential sum
over `C(n)`. -/
theorem expSum_rot (ψ : AddChar F ℂ) (n : F) {h : F × F} (hh : h ∈ circle 1) (c : F × F) :
    expSum (pairChar ψ) (circle n) (rot h c) = expSum (pairChar ψ) (circle n) c := by
  have hh' := mem_circle.1 hh
  have hb : (h.1, -h.2) ∈ circle 1 := mem_circle.2 (by simpa using hh')
  unfold expSum
  refine sum_nbij' (fun r => rot (h.1, -h.2) r) (fun r => rot h r) ?_ ?_ ?_ ?_ ?_
  · intro r hr
    simpa using rot_mem_circle hb (mem_coe.1 hr)
  · intro r hr
    simpa using rot_mem_circle hh (mem_coe.1 hr)
  · intro r _
    exact rot_rot_conj hh' r
  · intro r _
    have := rot_rot_conj (h := (h.1, -h.2)) (by simpa using hh') r
    simpa using this
  · intro r _
    simp only [pairChar_apply, Prod.fst_mul, Prod.snd_mul, rot]
    congr 1
    ring

/-- Distinct points of the unit circle rotate a nonzero frequency to distinct frequencies. -/
theorem rot_injOn (h2 : (2 : F) ≠ 0) {c : F × F} (hc : c ≠ 0) :
    Set.InjOn (fun h => rot h c) (↑(circle (1 : F)) : Set (F × F)) := by
  intro h hh h' hh' heq
  have hh1 := mem_circle.1 (mem_coe.1 hh)
  have hh2 := mem_circle.1 (mem_coe.1 hh')
  have e1 := congrArg Prod.fst heq
  have e2 := congrArg Prod.snd heq
  simp only [rot] at e1 e2
  set z1 := h.1 - h'.1 with hz1d
  set z2 := h.2 - h'.2 with hz2d
  have hz : z1 ^ 2 + z2 ^ 2 = 0 := by
    have hc1 : (z1 ^ 2 + z2 ^ 2) * c.1 = 0 := by
      linear_combination z1 * e1 + z2 * e2
    have hc2 : (z1 ^ 2 + z2 ^ 2) * c.2 = 0 := by
      linear_combination (-z2) * e1 + z1 * e2
    by_contra hne
    exact hc (Prod.ext ((mul_eq_zero.1 hc1).resolve_left hne)
      ((mul_eq_zero.1 hc2).resolve_left hne))
  have hdot : h.1 * z1 + h.2 * z2 = 0 := by
    have : (2 : F) * (h.1 * z1 + h.2 * z2) = 0 := by
      linear_combination hh1 - hh2 + hz
    exact (mul_eq_zero.1 this).resolve_left h2
  have hdet : h.2 * z1 - h.1 * z2 = 0 := by
    have : (h.2 * z1 - h.1 * z2) ^ 2 = 0 := by
      linear_combination (z1 ^ 2 + z2 ^ 2) * hh1 - (h.1 * z1 + h.2 * z2) * hdot + hz
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  have hz1 : z1 = 0 := by
    linear_combination (-z1) * hh1 + h.1 * hdot + h.2 * hdet
  have hz2 : z2 = 0 := by
    linear_combination (-z2) * hh1 + h.2 * hdot - h.1 * hdet
  exact Prod.ext (sub_eq_zero.1 hz1) (sub_eq_zero.1 hz2)

/-- **Kloosterman's bound for circles**: for a nontrivial additive character `ψ` of `F`, `n ≠ 0`
and a nonzero frequency `c ∈ F²`, `|∑_{v ∈ C(n)} ψ (c₁ v₁ + c₂ v₂)|⁴ ≤ 3 q² #C(n)`. -/
theorem norm_expSum_circle_pow_four_le {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (h2 : (2 : F) ≠ 0)
    {n : F} (hn : n ≠ 0) {c : F × F} (hc : c ≠ 0) :
    ‖expSum (pairChar ψ) (circle n) c‖ ^ 4 ≤
      3 * (Fintype.card F : ℝ) ^ 2 * (circle n).card := by
  have h := card_mul_norm_expSum_pow_four_le_of_injOn (isPrimitive_pairChar hψ) (circle n)
    (rot_injOn h2 hc) (c := c) fun h hh => by rw [expSum_rot ψ n hh c]
  have hE : ((circle n).addEnergy (circle n) : ℝ) ≤ 3 * ((circle n).card : ℝ) ^ 2 := by
    exact_mod_cast addEnergy_circle_le h2 hn
  rw [← card_circle_eq_card_circle_one h2 hn, Fintype.card_prod] at h
  rcases Nat.eq_zero_or_pos (circle n).card with h0 | hpos
  · rw [card_eq_zero.1 h0, expSum, sum_empty, norm_zero]
    simp
  have hpos' : (0 : ℝ) < (circle n).card := by exact_mod_cast hpos
  refine le_of_mul_le_mul_left ?_ hpos'
  calc ((circle n).card : ℝ) * ‖expSum (pairChar ψ) (circle n) c‖ ^ 4
      ≤ ((Fintype.card F * Fintype.card F : ℕ) : ℝ) *
          ((circle n).addEnergy (circle n) : ℝ) := h
    _ ≤ ((Fintype.card F * Fintype.card F : ℕ) : ℝ) * (3 * ((circle n).card : ℝ) ^ 2) := by
        gcongr
    _ = _ := by push_cast; ring

end Circle

end Kloosterman
