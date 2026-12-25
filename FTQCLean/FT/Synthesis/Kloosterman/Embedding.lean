/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Synthesis.NormEquation
import FTQCLean.ForMathlib.NumberTheory.ZsqrtdTwo

/-!
# `ℤ[√2]` inside `ℤ[ω]`

The ring `ℤ[√2]` (Mathlib's `ℤ√2`) embeds in `ℤ[ω]` by `a + b√2 ↦ ofRI a b 0 0`
(`ZOmega.ofZsqrtd`). Its image is fixed by complex conjugation, and `ℤ[ω] = ℤ[√2] ⊕ ℤ[√2] ω`
as a module (`ZOmega.eq_ofZsqrtd_add_ofZsqrtd_mul`). The relative norm `t ↦ t t̄` takes values
in `ℤ[√2]` (`ZOmega.relNorm`), and its norm to `ℤ` is the field norm of `ℤ[ω]`.

This is the setting of the divisor sums in the unconditional proof of the norm equation
(Gottesman, Theorem 15.2 (i); `docs/paper-gaps/thm15_2_clause_i.tex`).
-/

namespace CliffordTExact

namespace ZOmega

open Zsqrtd

/-- `ℤ[ω]` is an integral domain: it is a subring of `ℂ`. -/
instance : IsDomain ZOmega := Function.Injective.isDomain toCHom toC_injective

/-- Complex conjugation of `ℤ[ω]` as a ring homomorphism. -/
def conjHom : ZOmega →+* ZOmega where
  toFun := conj
  map_one' := by ext <;> rfl
  map_mul' := conj_mul
  map_zero' := by ext <;> rfl
  map_add' := conj_add

@[simp] theorem conjHom_apply (x : ZOmega) : conjHom x = conj x := rfl

/-- The embedding `ℤ[√2] → ℤ[ω]`, `a + b√2 ↦ a + b(ω - ω³)`. -/
def ofZsqrtd : ℤ√2 →+* ZOmega where
  toFun x := ofRI x.re x.im 0 0
  map_one' := by ext; all_goals simp [ofRI]
  map_mul' x y := by ext <;> simp [ofRI] <;> ring
  map_zero' := by ext <;> simp [ofRI]
  map_add' x y := by
    ext <;> simp only [ofRI, Zsqrtd.re_add, Zsqrtd.im_add, add_a, add_b, add_c, add_d] <;> ring

theorem ofZsqrtd_apply (x : ℤ√2) : ofZsqrtd x = ofRI x.re x.im 0 0 := rfl

@[simp] theorem ofZsqrtd_a (x : ℤ√2) : (ofZsqrtd x).a = x.re := by simp [ofZsqrtd_apply, ofRI]
@[simp] theorem ofZsqrtd_b (x : ℤ√2) : (ofZsqrtd x).b = x.im := by simp [ofZsqrtd_apply, ofRI]
@[simp] theorem ofZsqrtd_c (x : ℤ√2) : (ofZsqrtd x).c = 0 := by simp [ofZsqrtd_apply, ofRI]
@[simp] theorem ofZsqrtd_d (x : ℤ√2) : (ofZsqrtd x).d = -x.im := by
  simp [ofZsqrtd_apply, ofRI]

theorem ofZsqrtd_injective : Function.Injective ofZsqrtd := by
  intro x y h
  have h1 := congrArg ZOmega.a h
  have h2 := congrArg ZOmega.b h
  simp only [ofZsqrtd_a, ofZsqrtd_b] at h1 h2
  exact Zsqrtd.ext h1 h2

theorem conj_ofZsqrtd (x : ℤ√2) : conj (ofZsqrtd x) = ofZsqrtd x := by
  ext <;> simp

theorem bul_ofZsqrtd (x : ℤ√2) : bul (ofZsqrtd x) = ofZsqrtd (star x) := by
  ext <;> simp

theorem ofZsqrtd_sqrtd : ofZsqrtd Zsqrtd.sqrtd = s2 := by
  ext <;> simp [s2]

/-- The elements of `ℤ[ω]` fixed by complex conjugation are those of `ℤ[√2]`. -/
theorem exists_eq_ofZsqrtd_of_conj_eq {z : ZOmega} (h : conj z = z) :
    ∃ x : ℤ√2, z = ofZsqrtd x := by
  have hc : z.c = 0 := by have := congrArg ZOmega.c h; simp at this; omega
  have hd : z.d = -z.b := by have := congrArg ZOmega.b h; simp at this; omega
  exact ⟨⟨z.a, z.b⟩, by ext <;> simp [hc, hd]⟩

/-- The relative norm `t ↦ t t̄` of `ℤ[ω]` over `ℤ[√2]`. -/
def relNorm (t : ZOmega) : ℤ√2 := ⟨(normSq t).a, (normSq t).b⟩

theorem ofZsqrtd_relNorm (t : ZOmega) : ofZsqrtd (relNorm t) = normSq t := by
  rw [normSq_eq]
  ext <;> simp [relNorm, normSq_eq]

theorem relNorm_eq_iff {t : ZOmega} {x : ℤ√2} : relNorm t = x ↔ normSq t = ofZsqrtd x := by
  rw [← ofZsqrtd_relNorm, ofZsqrtd_injective.eq_iff]

theorem relNorm_mul (t s : ZOmega) : relNorm (t * s) = relNorm t * relNorm s := by
  apply ofZsqrtd_injective
  rw [map_mul, ofZsqrtd_relNorm, ofZsqrtd_relNorm, ofZsqrtd_relNorm, normSq_mul]

@[simp] theorem relNorm_one : relNorm 1 = 1 := by
  apply ofZsqrtd_injective
  rw [ofZsqrtd_relNorm, map_one, normSq, one_mul]
  ext <;> rfl

theorem relNorm_ofZsqrtd (x : ℤ√2) : relNorm (ofZsqrtd x) = x * x := by
  apply ofZsqrtd_injective
  rw [ofZsqrtd_relNorm, normSq, conj_ofZsqrtd, map_mul]

/-- The field norm of `ℤ[ω]` is the norm of the relative norm. -/
theorem norm_relNorm (t : ZOmega) : (relNorm t).norm = fieldNorm t := by
  simp only [relNorm, normSq_eq, Zsqrtd.norm_def, fieldNorm]
  ring

theorem fieldNorm_ofZsqrtd (x : ℤ√2) : fieldNorm (ofZsqrtd x) = x.norm ^ 2 := by
  rw [← norm_relNorm, relNorm_ofZsqrtd, Zsqrtd.norm_mul, sq]

theorem ofZsqrtd_dvd_ofZsqrtd_iff {x y : ℤ√2} : ofZsqrtd x ∣ ofZsqrtd y ↔ x ∣ y := by
  refine ⟨fun ⟨z, hz⟩ => ?_, fun h => map_dvd ofZsqrtd h⟩
  rcases eq_or_ne x 0 with rfl | hx
  · rw [map_zero, zero_mul] at hz
    rw [ofZsqrtd_injective (hz.trans (map_zero _).symm)]
  · -- `z` is real: `ofZsqrtd x (conj z - z) = 0`
    have hzc : conj z = z := by
      have h1 : ofZsqrtd x * conj z = ofZsqrtd x * z := by
        rw [← hz, ← conj_ofZsqrtd x, ← conj_mul, ← hz, conj_ofZsqrtd]
      have hx' : ofZsqrtd x ≠ 0 := fun h => hx (ofZsqrtd_injective (h.trans (map_zero _).symm))
      exact mul_left_cancel₀ hx' h1
    have hc : z.c = 0 := by have := congrArg ZOmega.c hzc; simp at this; omega
    have hd : z.d = -z.b := by have := congrArg ZOmega.b hzc; simp at this; omega
    refine ⟨⟨z.a, z.b⟩, ofZsqrtd_injective ?_⟩
    rw [hz, map_mul]
    congr 1
    ext <;> simp [hc, hd]

/-- `ℤ[ω] = ℤ[√2] ⊕ ℤ[√2] ω`: the first coordinate. -/
def fst (t : ZOmega) : ℤ√2 := ⟨t.a - t.c, -t.d⟩

/-- `ℤ[ω] = ℤ[√2] ⊕ ℤ[√2] ω`: the second coordinate. -/
def snd (t : ZOmega) : ℤ√2 := ⟨t.b + t.d, t.c⟩

theorem eq_ofZsqrtd_add_ofZsqrtd_mul (t : ZOmega) :
    t = ofZsqrtd (fst t) + ofZsqrtd (snd t) * omega8 := by
  ext <;> simp [fst, snd, omega8]

theorem fst_ofZsqrtd_add (α β : ℤ√2) : fst (ofZsqrtd α + ofZsqrtd β * omega8) = α := by
  ext; all_goals simp [fst, omega8]

theorem snd_ofZsqrtd_add (α β : ℤ√2) : snd (ofZsqrtd α + ofZsqrtd β * omega8) = β := by
  ext <;> simp [snd, omega8]

theorem fst_add (t s : ZOmega) : fst (t + s) = fst t + fst s := by
  ext <;> simp [fst] <;> ring

theorem snd_add (t s : ZOmega) : snd (t + s) = snd t + snd s := by
  ext
  · simp only [snd, add_b, add_d, Zsqrtd.re_add]; ring
  · simp only [snd, add_c, Zsqrtd.im_add]

theorem fst_ofZsqrtd_mul (x : ℤ√2) (t : ZOmega) : fst (ofZsqrtd x * t) = x * fst t := by
  ext <;> simp [fst] <;> ring

theorem snd_ofZsqrtd_mul (x : ℤ√2) (t : ZOmega) : snd (ofZsqrtd x * t) = x * snd t := by
  ext <;> simp [snd] <;> ring

/-- An element of `ℤ[ω]` is divisible by `x ∈ ℤ[√2]` iff both of its coordinates over
`ℤ[√2]` are. -/
theorem ofZsqrtd_dvd_iff {x : ℤ√2} {t : ZOmega} : ofZsqrtd x ∣ t ↔ x ∣ fst t ∧ x ∣ snd t := by
  constructor
  · rintro ⟨s, rfl⟩
    rw [fst_ofZsqrtd_mul, snd_ofZsqrtd_mul]
    exact ⟨dvd_mul_right _ _, dvd_mul_right _ _⟩
  · rintro ⟨⟨α, hα⟩, ⟨β, hβ⟩⟩
    refine ⟨ofZsqrtd α + ofZsqrtd β * omega8, ?_⟩
    conv_lhs => rw [eq_ofZsqrtd_add_ofZsqrtd_mul t, hα, hβ]
    rw [map_mul, map_mul]
    ring

end ZOmega

end CliffordTExact
