/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.DistanceFour.SidonFamily
import FTQCLean.Stabilizer.CheckCost.Layouts.PairedChecks
import FTQCLean.Quantum.Code.Enumerators.ThinSelection
import Mathlib.FieldTheory.Finite.Extension

/-!
# Quaternary shortening of the binary Sidon family

Use a basis over the four-element subfield. Scalar multiplication
by either primitive cube root preserves the paired check structure.
This reduces the number of binary shortening conditions from
`(2m)(2m-1)/2` to `m²` even when the circle generator is arbitrary.
-/

open Module NormOneSidon

namespace Symp.Checks.Circle

variable {m M : ℕ} {K : Type*} [Field K] [Algebra GF4 K] {a : K}

/-- Both nontrivial cube roots in the extension already lie in
the quaternary subfield. -/
private theorem scalar (ha : orderOf a = 3 * M) (i : Fin M) :
    ∃ u : GF4, algebraMap GF4 K u = a ^ M := by
  have h₂ := cube_root ha (Nat.zero_lt_of_lt i.isLt)
  let f := algebraMap GF4 K
  have hs : f GF4.ω + f (GF4.ω ^ 2) = -1 := by
    rw [← map_add, show GF4.ω + GF4.ω ^ 2 = -1 by decide, map_neg, map_one]
  have hp : f GF4.ω * f (GF4.ω ^ 2) = 1 := by
    rw [← map_mul, show GF4.ω * GF4.ω ^ 2 = 1 by decide, map_one]
  have he : (f GF4.ω - a ^ M) * (f (GF4.ω ^ 2) - a ^ M) = 0 := by
    linear_combination h₂ + hp - a ^ M * hs
  rcases mul_eq_zero.mp he with h | h
  · exact ⟨GF4.ω, sub_eq_zero.mp h⟩
  exact ⟨GF4.ω ^ 2, sub_eq_zero.mp h⟩

variable [Algebra F2 K] [IsScalarTower F2 GF4 K]

/-- Read each extension coordinate as a pair of binary coordinates. -/
theorem paired (ha : orderOf a = 3 * M) (f : K ≃ₗ[GF4] (Fin m → GF4)) :
    Paired (checks M a ((f.restrictScalars F2).trans (gf4Equiv _).symm)) := by
  intro i
  obtain ⟨u, hu⟩ := scalar ha i
  have he : point a (i, 1) = u • point a (i, 0) := by
    simp only [point, Fin.val_zero, Fin.val_one, zero_mul, one_mul, add_zero,
      Algebra.smul_def, hu, pow_add]
    rw [mul_comm]
  refine ⟨u, fun j => ?_⟩
  change f (point a (i, 1)) j = u * f (point a (i, 0)) j
  rw [he, map_smul, Pi.smul_apply, smul_eq_mul]

/-- The circle triples admit paired quaternary coordinates. -/
theorem exists_paired (hm : Odd m) :
    ∃ g : Fin m ⊕ Fin m → Symp (Fin ((2 ^ m + 1) / 3)) F2,
      Paired g ∧ Separate g ∧ PairUnique g := by
  have hp : 0 < m := hm.pos
  let L := GaloisField 2 (2 * m)
  have hf : finrank F2 L = 2 * m := GaloisField.finrank 2 (by omega)
  obtain ⟨σ⟩ : Nonempty (GF4 →ₐ[F2] L) :=
    FiniteField.nonempty_algHom_of_finrank_dvd (by
      rw [GF4.finrank_eq_two, hf]; exact dvd_mul_right _ _)
  let _ : Algebra GF4 L := σ.toAlgebra
  let f : L ≃ₗ[GF4] (Fin m → GF4) := LinearEquiv.ofFinrankEq _ _ (by
    have := Module.finrank_mul_finrank F2 GF4 L
    rw [hf, GF4.finrank_eq_two] at this
    rw [finrank_pi, Fintype.card_fin]
    omega)
  obtain ⟨a, ha⟩ := generator hp
  have hb : orderOf a = 3 * ((2 ^ m + 1) / 3) := by
    rw [ha, Nat.mul_div_cancel' (three_dvd hm)]
  exact ⟨_, paired hb f, good hb ha⟩

end Symp.Checks.Circle

namespace StabCode

variable {m n k h : ℕ}

/-- The quaternary dyadic test. -/
theorem exists_circle_multiple (hm : Odd m) (hk : m ^ 2 < 2 ^ k)
    (hn : 2 ^ k ∣ n) (hs : 3 * (n + m ^ 2) ≤ 2 ^ m + 1) :
    ∃ S : StabCode (Fin n), S.rank ≤ 2 * m ∧ S.DistGE 5 := by
  obtain ⟨g, hp, hg, hu⟩ := Symp.Checks.Circle.exists_paired hm
  have he : Fintype.card (Fin m × Fin m) = m ^ 2 := by simp [sq]
  have ht := F2.selects_power (Symp.Checks.cross g) (by rw [he]; exact hk) hn
  rw [he] at ht
  simpa only [Fintype.card_fin] using hp.shorten hu hg ht (by rw [Fintype.card_fin]; omega)

theorem leastRank_five_circle_pow (hm : Odd m) (hk : m ^ 2 < 2 ^ k)
    (hs : 3 * (2 ^ k + m ^ 2) ≤ 2 ^ m + 1) : leastRank (2 ^ k) 5 ≤ 2 * m := by
  obtain ⟨S, hr, hd⟩ := exists_circle_multiple hm hk (dvd_refl _) hs
  exact (leastRank_le hd).trans hr

/-- A second test using the full two-fifths shell when more
candidates are available. -/
theorem leastRank_five_circle_shell (hm : Odd m) (hd : 20 * (m ^ 2 / 2 + 1) ≤ n / 2)
    (hn : 15 * (n / 2) ≤ 2 ^ m + 1) : leastRank n 5 ≤ 2 * m + n % 2 := by
  obtain ⟨g, hp, hg, hu⟩ := Symp.Checks.Circle.exists_paired hm
  have he : Fintype.card (Fin m × Fin m) = m ^ 2 := by simp [sq]
  obtain ⟨e, he'⟩ := BinaryShell.select (Symp.Checks.cross g) (h := n / 2)
    (by rw [Fintype.card_fin]; omega) (by rw [he]; exact hd)
  obtain ⟨S, hr, hd'⟩ := (hu.pick e).code (hg.pick e) (hp.commute he')
  rw [Fintype.card_sum, Fintype.card_fin, ← two_mul] at hr
  exact (leastRank_pad (d := 5) (by omega : 2 * (n / 2) ≤ n)).trans
    (Nat.add_le_add ((leastRank_le hd').trans hr) (by omega))

/-- Uniform additive bound including an optional padding qubit. -/
theorem leastRank_five_circle (hm : Odd m) (hd : 20 * (m ^ 2 / 2 + 1) ≤ n / 2)
    (hn : 3 * (n + F2.spare (m ^ 2)) ≤ 2 ^ m + 1) :
    leastRank n 5 ≤ 2 * m + n % 2 := by
  obtain ⟨g, hp, hg, hu⟩ := Symp.Checks.Circle.exists_paired hm
  have he : Fintype.card (Fin m × Fin m) = m ^ 2 := by simp [sq]
  have ht := F2.selects_even (Symp.Checks.cross g) (h := n / 2) (by rw [he]; exact hd)
  rw [he] at ht
  obtain ⟨S, hr, he'⟩ := hp.shorten hu hg ht (by rw [Fintype.card_fin]; omega)
  rw [Fintype.card_fin] at hr
  exact (leastRank_pad (d := 5) (by omega : 2 * (n / 2) ≤ n)).trans
    (Nat.add_le_add ((leastRank_le he').trans hr) (by omega))

end StabCode
