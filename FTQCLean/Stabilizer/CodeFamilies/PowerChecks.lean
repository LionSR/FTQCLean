/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Qudit.SplitPower
import FTQCLean.Stabilizer.Bounds.Counting

/-!
# Binary power checks as Pauli stabilizers

Instantiate the balanced-grid construction with `F₂` and keep the group
of stabilizing Pauli operators. The syndrome model can therefore use the
same parameters as the abstract Hilbert-space construction. The labels
need only occupy whole binary grids. The number of grids is arbitrary.
-/

open Module Finset QCode.PowerChecks

namespace StabCode

variable {n d m r t : ℕ}

/-- Balanced binary points give a stabilizer with no low-weight
nonzero element in its entire normalizer modulo phases. -/
theorem power_checks {L : Type*} [Field L] [Algebra F2 L] [FiniteDimensional F2 L]
    {x : Fin n → L} {α : L} {S : Finset ℕ} (hx : Function.Injective x)
    (hα : α ∉ Set.range (algebraMap F2 L)) (hc : Covers F2 α S (2 * t))
    (hb : Balanced x (fun _ => (1 : F2)) S) :
    ∃ C : StabCode (Fin n), C.rank ≤ 2 + #S * finrank F2 L ∧ C.DistGE (2 * t + 1) := by
  obtain ⟨C,hC⟩ := exists_hat_eq (hb.isIsotropic α)
  refine ⟨C,?_,?_⟩
  · rw [rank,hC]
    exact rank_le _ _ _ _
  rw [distGE_iff_symp, hC]
  intro v hv hd
  rw [QCode.PowerChecks.distance hx (fun _ => one_ne_zero) hα hc hv hd]
  exact zero_mem _

/-- New finite Pauli version of `QCode.PowerChecks.of_blocks`.
Choosing `r = 2` for even `m` eliminates every fourth power check. -/
theorem power_grid (hr : 2 ≤ r) (hrm : r ∣ m) (hd : dimension 2 t ≤ d)
    (hdm : d ≤ m) (hn : n ≤ 2 ^ m) (hdn : 2 ^ d ∣ n) :
    ∃ C : StabCode (Fin n), C.rank ≤ 2 + count 2 r t * m ∧ C.DistGE (2 * t + 1) := by
  classical
  have hm : 0 < m := by unfold dimension at hd; omega
  have : NeZero m := ⟨hm.ne'⟩
  let L := FiniteField.Extension F2 2 m
  let _ : Algebra F2 L := FiniteField.instAlgebraExtension F2 2 m
  have hL : finrank F2 L = m := FiniteField.finrank_extension F2 2 m
  have hK : Fintype.card F2 = 2 := ZMod.card 2
  obtain ⟨α,hα,hpα⟩ := exists_multiplier (K := F2) (L := L) hr (by rwa [hL])
  have hc := covers_paid hr hpα t
  rw [hK] at hc
  let b := n / 2 ^ d
  have hbn : b * 2 ^ d = n := Nat.div_mul_cancel hdn
  have hb : b ≤ 2 ^ (m - d) := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2 ^ d)
    rwa [hbn,← pow_add,Nat.sub_add_cancel hdm]
  let E : ((Fin (m - d) → F2) × (Fin d → F2)) ≃ₗ[F2] L :=
    LinearEquiv.ofFinrankEq _ _ (by simp [hL,Nat.sub_add_cancel hdm])
  let e : Fin b ↪ (Fin (m - d) → F2) :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa [hK] using hb))
  let a : Fin n ≃ (Fin b × (Fin d → F2)) := Fintype.equivOfCardEq (by simp [hK,hbn])
  let x (i : Fin b × (Fin d → F2)) := E (e i.1,0) + ∑ j, E (0,Pi.single j (i.2 j))
  have hx : Function.Injective x := grid_injective E e (Function.Embedding.refl F2)
  have hbal : Balanced x (fun _ => (1 : F2)) (paid 2 r t) := by
    have ha := grid_balanced (K := F2) (L := L) (D := maxDigits 2 t) (S := paid 2 r t) (d := d)
      (by rw [hK]; exact paid_digits 2 r t)
      (by simpa [dimension,two_mul] using hd) (fun _ : F2 => 1)
      (by simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_ofNat, mul_one]
          decide) (fun i => E (e i,0))
      (fun j z => E (0,Pi.single j z))
    simpa only [prod_const_one] using ha
  have hf : Balanced (x ∘ a) (fun _ => (1 : F2)) (paid 2 r t) := by
    intro c d f g
    exact (a.sum_comp (fun i => 1 * (c + f (powers _ (x i))) *
      (d + g (powers _ (x i))))).trans (hbal c d f g)
  simpa only [card_paid (by decide : 1 < 2),hL] using
    power_checks (hx.comp a.injective) hα hc hf

/-- In particular each multiple of eight needs at most `m+2` checks
for single-error correction, with no requirement that `m` be even. -/
theorem single_grid (hm : 3 ≤ m) (hn : n ≤ 2 ^ m) (hdn : 8 ∣ n) :
    ∃ C : StabCode (Fin n), C.rank ≤ m + 2 ∧ C.DistGE 3 := by
  have hc : count 2 m 1 = 1 := by
    have h := Nat.one_lt_pow (by omega : m ≠ 0) (by decide : 1 < 2)
    unfold count
    rw [Nat.div_eq_of_lt h]
  simpa only [hc,one_mul,add_comm 2 m] using
    power_grid (t := 1) (d := 3) (by omega) (dvd_refl m) (by decide) hm hn hdn

end StabCode
