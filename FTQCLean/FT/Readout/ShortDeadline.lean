/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Latin.SharedSizing
import FTQCLean.FT.Readout.ActiveControls

/-!
# A sharp gate and control price at short deadlines

The costs below count both tree gates and interactions. In the range
`1 ≪ T ≪ √k` one and the same circuit has gate excess asymptotic
to `12k/T`, at most `(3+o(1))k/T` control wires and `o(k/T)` spare
physical qubits. The gate and control coefficients are both necessary.
All estimates here are finite over the natural numbers.
-/

namespace PauliReadout

variable {n k A T G : ℕ}

/-- Width and gate converses on the very same plan. No restriction
on the number of extra sites, redundant checks or sign corrections. -/
theorem Direct.short_lower (p : Direct n k A G T) :
    3 * k ≤ (T + 3) * A ∧ ∃ e, G = n + 2 * k + e ∧ 12 * k ≤ (T + 30) * e := by
  obtain ⟨P, hk, ha, hg, ht⟩ := p
  obtain ⟨_, R, _, hc, hw, hu, _⟩ := P.active_profile hk ht
  have hl : n + 2 * k ≤ G := by omega
  refine ⟨?_, G - (n + 2 * k), by omega, Direct.copy_charge (n := n) (A := A) ?_⟩
  · linarith [Nat.mul_le_mul_left T (hc.trans ha), Nat.zero_le P.copies]
  rw [Nat.add_sub_of_le hl]
  exact ⟨P, hk, ha, hg, ht⟩

namespace Shared

variable {b h z x y c q : ℕ}

/-- Actual readout certificates at an arbitrary fanout cap.
`R` is redundancy, `C` counts extra control wires and `e` is
the entire premium over `n+2k` gates. -/
def Meets (k T R C e : ℕ) : Prop :=
  ∀ n A, k + R ≤ n → n - k + C ≤ A → Direct n k A (n + 2 * k + e) T

theorem deadline (k : ℕ) (hz : 1 ≤ z) (hc : z ≤ 2 ^ h) (ht : h + 30 ≤ T) :
    let d := T - (h + 8)
    let b := (T - h) / 3 - 1
    ∃ R C e, Meets k T R C e ∧
      R * (z * d) ≤ 3 * k + (3 * k.sqrt + 22 * b) * (z * d) ∧
      (R + C) * d ≤ 3 * k + (8 * k.sqrt + 23 * b) * d ∧
      e * (z * d) ≤ (12 * z + 3) * k + (12 * k.sqrt + 54 * b) * (z * d) := by
  let d := T - (h + 8)
  let b := (T - h) / 3 - 1
  have hb : 9 ≤ b := by unfold b; omega
  have hd : d ≤ 3 * (b - 1) := by unfold b d; omega
  have hl {x a v u D : ℕ} (h : x * D ≤ v + u * D) (ha : a ≤ 3 * D) :
      x * a ≤ 3 * v + u * a := by
    rcases le_total u x with hh | hh
    · have hh' := Nat.mul_le_mul_left (x - u) ha
      rw [Nat.sub_mul, Nat.sub_mul] at hh'
      have hd := Nat.mul_le_mul_right a hh
      have he := Nat.mul_le_mul_right (3 * D) hh
      have hm : x * a + u * (3 * D) ≤ x * (3 * D) + u * a := by omega
      linarith
    exact le_add_left (Nat.mul_le_mul_right _ hh)
  obtain ⟨R, C, e, hp, hr, ha, he⟩ := pack k hb hz hc
  have hh : z * d ≤ 3 * (z * (b - 1)) := by
    linarith [Nat.mul_le_mul_left z hd]
  refine ⟨R, C, e, fun n A hn hA => ?_, hl hr hh, hl ha hd, ?_⟩
  · exact (hp.direct (by omega) hn hA).mono le_rfl le_rfl le_rfl (by unfold b; omega)
  linarith [hl he hh]

/-- A uniform (conservative) threshold for relative precision
`1/q` in the scaled prices. -/
def threshold (q : ℕ) := max ((32 * q + 1) * (Nat.clog 2 (12 * q) + 8)) (360 * q)

private theorem rounding (hq : 1 ≤ q) (hk : (60 * q * T) ^ 2 ≤ k)
    (hb : b ≤ T) (hy : y ≤ 12 * k.sqrt + 54 * b) : 4 * q * y * T ≤ k := by
  have hs : 60 * q * T ≤ k.sqrt := Nat.le_sqrt.mpr (by rwa [← sq])
  have hg : 60 * T ≤ k.sqrt := by nlinarith
  have hw : y ≤ 13 * k.sqrt := by omega
  have hm := Nat.mul_le_mul hs hw
  linarith [Nat.sqrt_le' k, Nat.zero_le (q * T * k.sqrt)]

private theorem scale {d : ℕ} (hq : 1 ≤ q) (hz : 12 * q ≤ z) (hc : c ≤ 12)
    (ht : 0 < d) (hd : 32 * q * T ≤ (32 * q + 1) * d)
    (hy : 4 * q * y * T ≤ k)
    (hp : x * (z * d) ≤ (c * z + 3) * k + y * (z * d)) :
    q * x * T ≤ (c * q + 1) * k := by
  rcases le_total x y with hh | hh
  · linarith [Nat.mul_le_mul_left (q * T) hh, Nat.zero_le (c * q * k)]
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le hh
  have hf : 4 * q * w * d ≤ (4 * c * q + 1) * k := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < z)
    linarith [Nat.mul_le_mul_left (4 * q) hp, Nat.mul_le_mul_right k hz]
  have hh : (4 * c * q + 1) * T ≤ (4 * c * q + 3) * d := by
    rcases le_total T d with h | h
    · linarith [Nat.mul_le_mul_left (4 * c * q + 1) h]
    obtain ⟨a, h⟩ := Nat.exists_eq_add_of_le h
    rw [h] at hd ⊢
    have hc' : 4 * c * q + 1 ≤ 64 * q := by nlinarith
    linarith [Nat.mul_le_mul_right a hc']
  have he : 4 * q * w * T ≤ (4 * c * q + 3) * k := by
    apply Nat.le_of_mul_le_mul_left _ ht
    linarith [Nat.mul_le_mul_right T hf, Nat.mul_le_mul_left k hh]
  linarith

/-- **Sharp simultaneous costs.** Once `T` is large and `T²/k`
is small, all three budgets are within `k/(qT)` of their leading
terms. In particular the spare-space budget is lower order. -/
theorem near (hq : 1 ≤ q) (hT : threshold q ≤ T) (hk : (60 * q * T) ^ 2 ≤ k) :
    ∃ R C e, Meets k T R C e ∧ q * R * T ≤ k ∧
      q * (R + C) * T ≤ (3 * q + 1) * k ∧ q * e * T ≤ (12 * q + 1) * k := by
  let h := Nat.clog 2 (12 * q)
  let z := 12 * q
  let d := T - (h + 8)
  let b := (T - h) / 3 - 1
  change max ((32 * q + 1) * (h + 8)) (360 * q) ≤ T at hT
  obtain ⟨hT, hqT⟩ := max_le_iff.mp hT
  have ht : h + 30 ≤ T := by nlinarith
  have hd : 32 * q * T ≤ (32 * q + 1) * d := by
    have he : T = d + (h + 8) := by unfold d; omega
    nlinarith
  have hp : 0 < d := by unfold d; omega
  have hb : b ≤ T := by unfold b; omega
  obtain ⟨R, C, e, hm, hr, ha, he⟩ :=
    deadline k (show 1 ≤ z by unfold z; omega)
      (show z ≤ 2 ^ h from Nat.le_pow_clog (by decide) _) ht
  have hu {x y c : ℕ} (hc : c ≤ 12) (hy : y ≤ 12 * k.sqrt + 54 * b)
      (hx : x * (z * d) ≤ (c * z + 3) * k + y * (z * d)) :
      q * x * T ≤ (c * q + 1) * k :=
    scale hq le_rfl hc hp hd (rounding hq hk hb hy) hx
  refine ⟨R, C, e, hm, ?_, ?_, hu (by decide : 12 ≤ 12) le_rfl he⟩
  · have hi := hu (x := R) (y := 3 * k.sqrt + 22 * b) (by decide : 0 ≤ 12) (by omega)
      (by simpa only [zero_mul, zero_add] using hr)
    simpa using hi
  apply hu (y := 8 * k.sqrt + 23 * b) (by decide : 3 ≤ 12) (by omega)
  change (R + C) * d ≤ 3 * k + (8 * k.sqrt + 23 * b) * d at ha
  linarith [Nat.mul_le_mul_left z ha]

theorem threshold_le (hT : threshold q ≤ T) : 360 * q ≤ T :=
  (le_max_right _ _).trans hT

/-- Carry the same three budgets over to the true minimum
at all larger physical lengths, paying one wire for each
additional spectator. -/
theorem minimum (hq : 1 ≤ q) (hT : threshold q ≤ T) (hk : (60 * q * T) ^ 2 ≤ k) :
    ∃ R C, q * R * T ≤ k ∧ q * (R + C) * T ≤ (3 * q + 1) * k ∧
      ∀ n A, k + R ≤ n → n - k + C ≤ A →
        ∃ e, deadlineGates n k A T = n + 2 * k + e ∧
          Direct n k A (n + 2 * k + e) T ∧
          12 * q * k ≤ q * e * T + k ∧ q * e * T ≤ (12 * q + 1) * k := by
  obtain ⟨R, C, e, ha, hr, hw, he⟩ := near hq hT hk
  refine ⟨R, C, hr, hw, fun n A hn hA => ?_⟩
  obtain ⟨hd, hu⟩ := deadlineGates_spec (ha n A hn hA)
  obtain ⟨_, e', hg, ht⟩ := hd.short_lower
  rw [hg] at hd hu
  refine ⟨e', hg, hd, ?_, le_trans ?_ he⟩
  · have hh := threshold_le hT
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < T + 30)
    linarith [Nat.mul_le_mul_right k hh, Nat.mul_le_mul_left (q * T) ht]
  gcongr
  omega

end Shared

end PauliReadout
