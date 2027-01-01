/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.Repetition.Basis

/-!
# An odd repetition code with weight-four checks and degree at most four

Take all cyclic windows of length four and omit the last one. In
characteristic two the check is a third finite difference. A cyclic
difference cannot be a nonzero constant on an odd number of sites,
which proves that two changes of basis preserve the kernel.
-/

open Finset Matrix CSSCode

namespace HGP.FourSite

variable {m t : ℕ}

/-- Four consecutive sites, with modular addition on the columns. -/
def sites (i : Fin m) :=
  univ.image fun k : Fin 4 => i.castSucc + Fin.ofNat (m + 1) k.val

def check (m : ℕ) : Matrix (Fin m) (Fin (m + 1)) F2 :=
  Matrix.of fun i j => if j ∈ sites i then 1 else 0

private theorem window_injective (hm : 4 ≤ m + 1) (i : Fin m) :
    Function.Injective fun k : Fin 4 => i.castSucc + Fin.ofNat (m + 1) k.val := by
  intro a b h
  have he := congrArg Fin.val (add_left_cancel h)
  change a.val % (m + 1) = b.val % (m + 1) at he
  rw [Nat.mod_eq_of_lt (a.isLt.trans_le hm),
    Nat.mod_eq_of_lt (b.isLt.trans_le hm)] at he
  exact Fin.ext he

theorem row (hm : 4 ≤ m + 1) (i : Fin m) : hammingNorm ((check m).row i) = 4 := by
  have he : (univ.filter fun j => (check m).row i j ≠ 0) = sites i := by
    ext j
    simp [check]
  rw [hammingNorm, he, sites, card_image_of_injective _ (window_injective hm i), card_univ,
    Fintype.card_fin]

theorem col (m : ℕ) : (check m).ColWeightLe 4 := by
  intro j
  let S := univ.filter fun i => (check m).col j i ≠ 0
  let f (k : Fin 4) := j - Fin.ofNat (m + 1) k.val
  have hs : S.image Fin.castSucc ⊆ univ.image f := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    have hm : j ∈ sites i := by simpa [S, check] using hi
    obtain ⟨k, _, hk⟩ := mem_image.mp hm
    exact mem_image.mpr ⟨k, mem_univ _, sub_eq_of_eq_add hk.symm⟩
  change S.card ≤ 4
  rw [← card_image_of_injective _ (Fin.castSucc_injective _)]
  exact (card_le_card hs).trans (card_image_le.trans (by simp))

private def diff (x : Fin (m + 1) → F2) (j : Fin (m + 1)) := x j + x (j + 1)

private theorem offset_add (m a b : ℕ) :
    Fin.ofNat (m + 1) a + Fin.ofNat (m + 1) b = Fin.ofNat (m + 1) (a + b) :=
  Fin.ext (Nat.add_mod a b (m + 1)).symm

private theorem diff_diff (x : Fin (m + 1) → F2) (j : Fin (m + 1)) :
    diff (diff x) j = x j + x (j + 2) := by
  unfold diff
  rw [add_assoc (x j), ← add_assoc (x (j + 1)), F2.add_self, zero_add, add_assoc,
    show (1 : Fin (m + 1)) + 1 = 2 from offset_add m 1 1]

theorem mulVec (hm : 4 ≤ m + 1) (x : Fin (m + 1) → F2) :
    check m *ᵥ x = openRepCheck m *ᵥ diff (diff x) := by
  funext i
  have hv : (check m *ᵥ x) i = ∑ j ∈ sites i, x j := by
    simp [Matrix.mulVec, dotProduct, check, ite_mul]
  rw [hv, sites, sum_image (window_injective hm i).injOn, Fin.sum_univ_four,
    openRepCheck_mulVec_apply, diff_diff, diff_diff, ← Fin.coeSucc_eq_succ,
    add_assoc i.castSucc, show (1 : Fin (m + 1)) + 2 = 3 from offset_add m 1 2]
  change x (i.castSucc + 0) + x (i.castSucc + 1) + x (i.castSucc + 2) +
    x (i.castSucc + 3) = _
  rw [add_zero]
  abel

private theorem diff_ker (hm : Odd (m + 1)) (x : Fin (m + 1) → F2) :
    openRepCheck m *ᵥ diff x = 0 ↔ openRepCheck m *ᵥ x = 0 := by
  have hs : ∑ i, diff x i = 0 := by
    unfold diff
    have h : ∑ i, x (i + 1) = ∑ i, x i := Equiv.sum_comp (Equiv.addRight 1) x
    rw [sum_add_distrib, h, F2.add_self]
  have hk := repetition_kernel (ofCheck_openRepCheck_eq_span m)
  constructor
  · intro h
    rcases (hk _).mp h with hh | hh
    · funext i
      rw [openRepCheck_mulVec_apply, ← Fin.coeSucc_eq_succ]
      exact congrFun hh i.castSucc
    · obtain ⟨n, hn⟩ := hm
      simp only [hh, Pi.one_apply, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        hn, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, CharTwo.two_eq_zero,
        Nat.cast_one, zero_mul, zero_add, mul_one] at hs
      exact (one_ne_zero hs).elim
  · intro h
    rcases (hk _).mp h with rfl | rfl <;>
      exact (hk _).mpr (.inl (funext fun j => by simp [diff, F2.add_self]))

/-- Omitting a cyclic check leaves a full basis on odd block lengths. -/
theorem basis (hm : 4 ≤ m + 1) (ho : Odd (m + 1)) : RepBasis (check m) := by
  unfold RepBasis
  ext x
  rw [LinearCode.mem_ofCheck, LinearCode.mem_ofCheck, mulVec hm, diff_ker ho, diff_ker ho]

/-- The new quantum code lives on precisely the same two blocks as
the unrotated open square. -/
abbrev code (m : ℕ) := (hgp (check m) (check m)).toStabCode

theorem parameters (hm : 4 ≤ m + 1) (ho : Odd (m + 1)) :
    (code m).numLogical = 1 ∧ (code m).distance = (m + 1 : ℕ) ∧
      (hgpHX (check m) (check m)).RowWeightLe 8 ∧
      (hgpHZ (check m) (check m)).RowWeightLe 8 ∧
      (hgpHX (check m) (check m)).ColWeightLe 4 ∧
      (hgpHZ (check m) (check m)).ColWeightLe 4 := by
  have h := basis hm ho
  have hw : (check m).RowWeightLe 4 := fun i => (row hm i).le
  exact ⟨h.numLogical h, h.distance h, rowWeightLe_hgpHX hw (col m),
    rowWeightLe_hgpHZ (col m) hw, colWeightLe_hgpHX (col m) hw,
    colWeightLe_hgpHZ hw (col m)⟩

theorem no_link (hm : 4 ≤ m + 1) : links (check m) = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
  obtain ⟨q, _, hn, _, i, hi⟩ := mem_links.mp hp
  have he : (univ.filter fun j => (check m).row i j ≠ 0) = {q.1, q.2} := by
    ext j
    simp [hi]
  have hw := row hm i
  rw [hammingNorm, he, card_pair hn] at hw
  exact (by decide : 2 ≠ 4) hw

theorem basis_odd (ht : 3 ≤ t) (hm : m + 1 = 2 * t - 1) : RepBasis (check m) :=
  basis (by omega) ⟨t - 1, by omega⟩

/-- **The straight-line lower bound is attained at every odd
distance at least five.** -/
theorem optimal (ht : 3 ≤ t) (hm : m + 1 = 2 * t - 1) :
    (code m).leadingRisk t = ((2 * (m + 1) * (m + 1).choose t : ℕ) : ℝ) := by
  have h := basis_odd ht hm
  apply (h.optimal_iff h (by omega) hm).mpr
  constructor <;> intro i <;> rw [row (by omega)] <;> decide

/-- The bit-flip coefficient also has no turn correction. -/
theorem critical_bitFlip (ht : 3 ≤ t) (hm : m + 1 = 2 * t - 1) :
    (code m).CriticalLoss Pauli.bitFlip t ((m + 1) * (m + 1).choose t) := by
  have h := basis_odd ht hm
  have hd := StabCode.le_distance_iff.mp (h.distance h).ge
  have hc := criticalLoss_bitFlip (t := t) hd (by omega) (by omega)
  rw [h.count h (by omega) hm, no_link (by omega), card_empty, zero_mul, add_zero] at hc
  exact hc

end HGP.FourSite
