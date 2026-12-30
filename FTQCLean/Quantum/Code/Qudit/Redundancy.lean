/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Qudit.Every
import FTQCLean.Quantum.Code.Qudit.Projective
import FTQCLean.Quantum.Code.Qudit.VolumeDoubling

/-!
# Necessary and sufficient redundancy in a fixed quantum block

New finite comparison of packing and projective Gilbert–Varshamov
bounds. For prime powers, the least redundancy of an error-correcting
subspace code lies between the (capped) packing cost and twice the
packing cost less a central-binomial saving. We also give the tighter
direct projective cost. All costs count whole physical registers.
-/

open Module Finset

namespace QCode

variable {q n k t : ℕ}

theorem Feasible.singleton (h : Feasible q n k t) (hq : 2 ≤ q) (hk : 1 ≤ k) :
    k + 4 * t ≤ n := by
  obtain ⟨Q,hQ⟩ := h
  have ht := singleton_bound_pow (α := Fin q) (by simpa) hk
    (by simpa using hQ.finrank_eq) hQ.distGE
  rw [Fintype.card_fin] at ht
  omega

theorem Feasible.packing (h : Feasible q n k t) (hq : 2 ≤ q) (hk : 1 ≤ k) :
    q ^ k * quditVolume q t n ≤ q ^ n := by
  obtain ⟨Q,hQ⟩ := h
  have hK : 2 ≤ q ^ k := by
    exact hq.trans ((pow_one q).symm.le.trans (Nat.pow_le_pow_right (by omega) hk))
  simpa using hQ.packing hq (by simp) hK

/-- The empty logical register is always feasible. This convention
lets the optimum saturate at `n` if no nontrivial code exists. -/
theorem feasible_empty (hq : 2 ≤ q) (n t : ℕ) : Feasible q n 0 t := by
  let v := (1 : (Fin n → Fin q) → ℂ)
  have hv : v ≠ 0 := by
    intro he
    have := congrFun he (fun _ => ⟨0,by omega⟩)
    exact one_ne_zero this
  let Q := ℂ ∙ v
  have he : finrank ℂ Q = 1 := finrank_span_singleton hv
  refine ⟨Q,he.trans (pow_zero _).symm,le_distance_iff.mp ?_⟩
  rw [distance_eq_top_of_finrank_le_one he.le]
  exact le_top

theorem feasible_full (q n : ℕ) : Feasible q n n 0 := by
  refine ⟨⊤,?_,distGE_one _⟩
  simp [Module.finrank_fintype_fun_eq_card]

namespace Redundancy

open Classical in
/-- Maximum number of whole logical registers in the given block. -/
noncomputable def logical (q n t : ℕ) : ℕ :=
  Nat.findGreatest (fun k => Feasible q n k t) n

/-- Minimum number of redundant registers over all subspace codes. -/
noncomputable def optimal (q n t : ℕ) : ℕ := n - logical q n t

/-- Ceiling of the base-`q` logarithm of the radius-`t` Pauli ball. -/
def packing (q n t : ℕ) := Nat.clog q (quditVolume q t n)

/-- Number of lines of nonzero Pauli errors up to weight `2t`. -/
def lines (q n t : ℕ) := (quditVolume q (2 * t) n - 1) / (q - 1)

/-- Number of checks sufficient by projective averaging. -/
def sufficient (q n t : ℕ) := Nat.clog q (lines q n t)

/-- Whole registers saved relative to twice the packing cost. -/
def saving (q t : ℕ) := Nat.log q ((q - 1) * (2 * t).choose t)

theorem logical_le (q n t : ℕ) : logical q n t ≤ n := by
  classical
  exact Nat.findGreatest_le _

theorem achievable (hq : 2 ≤ q) (n t : ℕ) : Feasible q n (n - optimal q n t) t := by
  classical
  rw [optimal,Nat.sub_sub_self (logical_le _ _ _)]
  exact Nat.findGreatest_spec (P := fun k => Feasible q n k t) (Nat.zero_le n)
    (feasible_empty hq n t)

theorem minimal (hk : k ≤ n) (h : Feasible q n k t) : optimal q n t ≤ n - k := by
  classical
  have hle : k ≤ logical q n t := Nat.le_findGreatest hk h
  exact Nat.sub_le_sub_left hle n

theorem optimal_zero (q n : ℕ) : optimal q n 0 = 0 := by
  have h := minimal le_rfl (feasible_full q n)
  omega

/-- Necessary redundancy for arbitrary local dimension, with the
one-dimensional case included by capping the lower bound at `n`. -/
theorem lower (hq : 2 ≤ q) (n t : ℕ) :
    min n (max (4 * t) (packing q n t)) ≤ optimal q n t := by
  by_cases he : n ≤ optimal q n t
  · exact min_le_of_left_le he
  have h := achievable hq n t
  have hs := h.singleton hq (by omega)
  have hp := h.packing hq (by omega)
  have hp' : quditVolume q t n ≤ q ^ optimal q n t := by
    apply (Nat.mul_le_mul_left_iff (by positivity : 0 < q ^ (n - optimal q n t))).mp
    rw [← pow_add,Nat.sub_add_cancel (by omega : optimal q n t ≤ n)]
    exact hp
  exact min_le_of_right_le (max_le (by omega) (Nat.clog_le_of_le_pow hp'))

theorem no_capacity (hq : 2 ≤ q) (ht : n ≤ 4 * t) : optimal q n t = n := by
  have h := lower hq n t
  have hu : optimal q n t ≤ n := Nat.sub_le _ _
  omega

theorem lines_eq (q n t : ℕ) :
    (q - 1) * lines q n t = quditVolume q (2 * t) n - 1 := by
  refine Nat.mul_div_cancel' ?_
  rw [quditVolume,sum_range_succ']
  simp only [pow_zero,Nat.choose_zero_right,mul_one,Nat.add_sub_cancel]
  exact dvd_sum fun j _ => dvd_mul_of_dvd_left
    (dvd_pow (Nat.sub_one_dvd_pow_sub_one q 2) (Nat.succ_ne_zero j)) _

private theorem volume_low (q : ℕ) (hn : 1 ≤ n) (ht : 1 ≤ t) :
    q ^ 2 ≤ quditVolume q t n := by
  rw [quditVolume,sum_range_succ']
  have hs := single_le_sum (f := fun i => (q ^ 2 - 1) ^ (i + 1) * n.choose (i + 1))
    (fun _ _ => Nat.zero_le _) (mem_range.mpr ht)
  simp only [pow_zero,Nat.zero_add,Nat.choose_zero_right,one_mul,pow_one,
    Nat.choose_one_right] at hs ⊢
  have hh := Nat.mul_le_mul_left (q ^ 2 - 1) hn
  rw [mul_one] at hh
  omega

theorem lines_gt_one (hq : 2 ≤ q) (hn : 1 ≤ n) (ht : 1 ≤ t) : 1 < lines q n t := by
  by_contra! h
  have hh := Nat.mul_le_mul_left (q - 1) h
  rw [lines_eq,mul_one] at hh
  have hl := volume_low q hn (by omega : 1 ≤ 2 * t)
  have : q < q ^ 2 := by nlinarith
  omega

private theorem test_of_positive (hq : 2 ≤ q) (hk : k < n) (hp : sufficient q n t ≤ n - k) :
    projectiveTest q n k (2 * t) := by
  have h1 : lines q n t ≤ q ^ (n - k) := (Nat.clog_le_iff_le_pow hq).mp hp
  have h2 : 1 < q ^ ((n - k) + (n - k)) :=
    one_lt_pow₀ hq (by omega)
  have h3 : q ^ ((n - k) + (n - k)) ≤ q ^ (2 * n) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [projectiveTest,← lines_eq,mul_assoc]
  apply Nat.mul_lt_mul_of_pos_left _ (by omega : 0 < q - 1)
  refine (Nat.mul_le_mul_right _ h1).trans_lt ?_
  rw [Nat.mul_sub_left_distrib,← pow_add,← pow_add,show n - k + (n + k) = 2 * n by omega]
  omega

/-- A sufficient budget of redundant registers in every prime-power
dimension. The capacity statement is existential. -/
theorem feasible (hq : IsPrimePow q) (hk : k < n) (hp : sufficient q n t ≤ n - k) :
    Feasible q n k t :=
  feasible_of_projective hq hk.le (test_of_positive hq.one_lt hk hp)

theorem upper (hq : IsPrimePow q) (n t : ℕ) :
    optimal q n t ≤ min n (sufficient q n t) := by
  have hu : optimal q n t ≤ n := Nat.sub_le _ _
  refine le_min hu ?_
  by_cases hp : n ≤ sufficient q n t
  · exact hu.trans hp
  by_cases ht : t = 0
  · simp [ht,optimal_zero]
  have hs : 0 < sufficient q n t :=
    Nat.clog_pos hq.one_lt (lines_gt_one hq.one_lt (by omega) (by omega))
  have hf : Feasible q n (n - sufficient q n t) t := feasible hq (by omega) (by omega)
  exact (minimal (by omega) hf).trans (by omega)

/-- **Central binomial saving.** Counting distinct splittings and
nonzero scalar multiples together saves at least
`⌊log_q ((q−1) (2t choose t))⌋` whole registers. -/
theorem sufficient_add_saving (hq : 2 ≤ q) (ht : 1 ≤ t) (hn : 2 * t ≤ n) :
    sufficient q n t + saving q t ≤ 2 * packing q n t := by
  have hc : 0 < (2 * t).choose t := Nat.choose_pos (by omega)
  have hq' : 0 < q - 1 := by omega
  have hs : q ^ saving q t ≤ (q - 1) * (2 * t).choose t := Nat.pow_log_le_self _ (by positivity)
  have hv : quditVolume q t n ≤ q ^ packing q n t := Nat.le_pow_clog hq _
  have hl : 1 < lines q n t := lines_gt_one hq (by omega) ht
  have h : q ^ saving q t * lines q n t ≤ q ^ (2 * packing q n t) := by
    calc
      _ ≤ (q - 1) * (2 * t).choose t * lines q n t := Nat.mul_le_mul_right _ hs
      _ = (2 * t).choose t * (quditVolume q (2 * t) n - 1) := by rw [← lines_eq]; ring
      _ ≤ _ := QuditPauli.volume_doubling_sub_one q n t hq hn
      _ ≤ quditVolume q t n ^ 2 := by rw [sq]; gcongr; omega
      _ ≤ (q ^ packing q n t) ^ 2 := Nat.pow_le_pow_left hv _
      _ = _ := by rw [← pow_mul,mul_comm]
  have he : saving q t ≤ 2 * packing q n t := (Nat.pow_le_pow_iff_right hq).mp
    ((Nat.le_mul_of_pos_right _ (by omega : 0 < lines q n t)).trans h)
  have hcost : lines q n t ≤ q ^ (2 * packing q n t - saving q t) := by
    apply (Nat.mul_le_mul_left_iff (by positivity : 0 < q ^ saving q t)).mp
    rw [← pow_add,Nat.add_sub_of_le he]
    exact h
  have : sufficient q n t ≤ 2 * packing q n t - saving q t := Nat.clog_le_of_le_pow hcost
  omega

/-- **Two-sided cost of correcting `t` errors.** The lower estimate
applies to every code. The upper estimates are realized within the
same physical block, with a stabilizer construction over a finite field. -/
theorem bounds (hq : IsPrimePow q) (ht : 1 ≤ t) (hn : 2 * t ≤ n) :
    min n (max (4 * t) (packing q n t)) ≤ optimal q n t ∧
    optimal q n t ≤ min n (sufficient q n t) ∧
    sufficient q n t + saving q t ≤ 2 * packing q n t :=
  ⟨lower hq.one_lt n t,upper hq n t,sufficient_add_saving hq.one_lt ht hn⟩

end Redundancy

end QCode
