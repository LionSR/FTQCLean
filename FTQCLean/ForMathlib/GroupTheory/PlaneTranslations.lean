/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.GroupTheory.FinitePlaneEnergy

/-!
# Translations and shears in the Fourier decomposition

Moving a function along the plane multiplies the Fourier coefficients
by phases. A shear permutes them. This file keeps track of the cost
of each operation using only squared displacements.
-/

open Finset ZMod

namespace CayleyFamily.Plane

noncomputable section

variable {p : ℕ} [NeZero p] {G : Type*} [Group G] [Fintype G]
  {τ : ZMod p → ZMod p → G}

/-- Chord distance from the trivial character value. -/
def gap (a : ZMod p) := ‖stdAddChar a - 1‖

theorem gap_nonneg (a : ZMod p) : 0 ≤ gap a := norm_nonneg _

@[simp] theorem gap_zero : gap (0 : ZMod p) = 0 := by simp [gap]

theorem gap_pos {a : ZMod p} (ha : a ≠ 0) : 0 < gap a := by
  refine norm_pos_iff.mpr (sub_ne_zero.mpr fun h => ha (injective_stdAddChar ?_))
  rwa [AddChar.map_zero_eq_one]

theorem gap_le_two (a : ZMod p) : gap a ≤ 2 := by
  unfold gap
  exact (norm_sub_le _ _).trans (by rw [AddChar.norm_apply,norm_one]; norm_num)

theorem gap_neg (a : ZMod p) : gap (-a) = gap a := by
  simpa only [gap,AddChar.map_neg_eq_conj,map_sub,map_one] using
    Complex.norm_conj (stdAddChar a - 1)

theorem gap_add (a b : ZMod p) : gap (a + b) ≤ gap a + gap b := by
  have h : stdAddChar (a + b) - 1 =
      (stdAddChar a - 1) * stdAddChar b + (stdAddChar b - 1) := by
    rw [AddChar.map_add_eq_mul]
    ring
  unfold gap
  rw [h]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,AddChar.norm_apply,mul_one]

def shift (w : G → ℝ) (s g : G) := w (g * s)

def changeFn (w : G → ℝ) (s g : G) := w (g * s) - w g

omit [Fintype G] in
theorem packet_change (w : G → ℝ) (s g : G) (a b : ZMod p) :
    packet τ (changeFn w s) a b g = packet τ (shift w s) a b g - packet τ w a b g := by
  simp only [packet,changeFn,shift,Complex.ofReal_sub,mul_sub,sum_sub_distrib]

theorem mass_change_total (w : G → ℝ) (s : G) :
    ∑ a, ∑ b, mass τ (changeFn w s) a b = (p : ℝ)^4 * movement w s :=
  sum_mass τ _

/-- The group law for a pair of commuting translations. -/
def Additive (τ : ZMod p → ZMod p → G) :=
  ∀ u v c d, τ u v * τ c d = τ (u+c) (v+d)

omit [Fintype G] in
theorem packet_translation (hτ : Additive τ) (w : G → ℝ) (g : G) (a b c d : ZMod p) :
    packet τ (shift w (τ c d)) a b g =
      stdAddChar (-(a*c + b*d)) * packet τ w a b g := by
  unfold packet
  rw [← Equiv.sum_comp (Equiv.addRight c)
    (fun u => ∑ v, stdAddChar (a * u + b * v) * (w (g * τ u v) : ℂ)),mul_sum]
  refine sum_congr rfl fun u _ => ?_
  simp only [Equiv.coe_addRight]
  rw [← Equiv.sum_comp (Equiv.addRight d)
    (fun v => stdAddChar (a * (u + c) + b * v) * (w (g * τ (u+c) v) : ℂ)),mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [Equiv.coe_addRight,shift,mul_assoc g,hτ u v c d,← mul_assoc (stdAddChar _),
    ← AddChar.map_add_eq_mul]
  congr 2
  ring

theorem mass_translation (hτ : Additive τ) (w : G → ℝ) (a b c d : ZMod p) :
    mass τ (changeFn w (τ c d)) a b = gap (a*c + b*d) ^ 2 * mass τ w a b := by
  rw [← gap_neg,mass,mass,mul_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [packet_change,packet_translation hτ,← sub_one_mul,norm_mul,mul_pow]
  rfl

/-- The Fourier identity for the movement under a translation. -/
theorem movement_eq (hτ : Additive τ) (w : G → ℝ) (c d : ZMod p) :
    (p : ℝ)^4 * movement w (τ c d) =
      ∑ a, ∑ b, gap (a*c + b*d) ^ 2 * mass τ w a b := by
  rw [← mass_change_total (τ := τ)]
  simp_rw [mass_translation hτ]

/-- Conjugation by `s` adds `r` times the second coordinate to the first. -/
def Shear (τ : ZMod p → ZMod p → G) (s : G) (r : ZMod p) :=
  ∀ u v, s * τ u v = τ (u + r*v) v * s

omit [Fintype G] in
theorem packet_shear {s : G} {r : ZMod p} (hs : Shear τ s r) (w : G → ℝ) (g : G)
    (a b : ZMod p) :
    packet τ (shift w s) a b g = packet τ w a (b + r*a) (g*s) := by
  rw [packet,packet,sum_comm,sum_comm (f := fun u v => stdAddChar
    (a * u + (b + r * a) * v) * (w (g * s * τ u v) : ℂ))]
  refine sum_congr rfl fun v _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight (r*v))
    (fun u => stdAddChar (a*u + b*v) * (shift w s (g * τ u v) : ℂ))]
  refine sum_congr rfl fun u _ => ?_
  rw [Equiv.coe_addRight,shift,mul_assoc g s,hs,mul_assoc g]
  congr 2
  ring

private theorem sq_split (x y : ℂ) :
    ‖x‖ ^ 2 ≤ 3/2 * ‖y‖ ^ 2 + 3 * ‖y - x‖ ^ 2 := by
  have h : ‖x‖ ≤ ‖y‖ + ‖y - x‖ := by
    simpa using norm_sub_le y (y-x)
  nlinarith only [sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _)) |>.mpr h,
    sq_nonneg (‖y‖ - 2 * ‖y-x‖)]

/-- Domination by the shifted mass plus the displacement error. -/
theorem mass_shear {s : G} {r : ZMod p} (hs : Shear τ s r) (w : G → ℝ)
    (a b : ZMod p) :
    mass τ w a b ≤ 3/2 * mass τ w a (b + r*a) + 3 * mass τ (changeFn w s) a b := by
  unfold mass
  rw [← Equiv.sum_comp (Equiv.mulRight s)
    (fun g => ‖packet τ w a (b + r*a) g‖ ^ 2),mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun g _ => ?_
  rw [Equiv.coe_mulRight,packet_change,← packet_shear hs]
  exact sq_split _ _

/-- Interchanging the two axes interchanges their frequencies. -/
theorem mass_flip (τ : ZMod p → ZMod p → G) (w : G → ℝ) (a b : ZMod p) :
    mass (flip τ) w a b = mass τ w b a := by
  unfold mass packet
  refine sum_congr rfl fun g _ => ?_
  rw [sum_comm]
  simp only [flip,add_comm]

end

end CayleyFamily.Plane
