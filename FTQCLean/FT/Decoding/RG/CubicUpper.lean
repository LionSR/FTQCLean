/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.RG.CubicBarrier

/-!
# The energy barrier of the cubic code is at most logarithmic

Bravyi and Haah (arXiv:1105.4159, section "Optimality") show that their bound `c log L` is tight
for Haah's code 1: on the lattice of size `L = 2 ^ n`, the fractal operator `E^(n)` is a
nontrivial logical operator that can be built one qubit at a time through states with at most
`4 n + 4` defects. Here the same walk is given with the cruder count `12 n + 4`.

* `walk n a`: the sites flipped, in order: `walk 0 a = [a]`, and `walk (p + 1) a` is
  `walk p` at `a`, `a + 2^p e₀`, `a + 2^p e₁`, `a + 2^p e₂`. The `X` errors on the first qubit of
  these sites produce the pyramid of defects `a`, `a + 2^p e_j` (`syn_walk`).
* `cubic_upper`: for `L = 2 ^ n`, flipping the sites of `walk n 0` one at a time is a walk of
  single-qubit `X` errors from `0` to a logical operator that is not a stabilizer, through states
  with at most `12 n + 4` violated generators. It is detected by the `Z` operator on the first
  qubits of the plane `z = 0` (`plane_stab`, `plane_walk`).
* `barrierX`, `cubic_barrier_theta`: the energy barrier of the `X` logical operators (the least
  maximal number of defects over all such walks) lies strictly above `log₂₀ L - 1` and is at most
  `12 log₂ L + 4`, for `L = 2 ^ n ≥ 128`.
-/

open Finset CubicCore

namespace RGDecoder

namespace Cubic

variable {L : ℕ}

/-- The single-qubit `X` error on the first qubit at `v`. -/
def ex (v : V L) : Q L → F2 := Pi.single (0, v) 1

/-- The defect at `c`. -/
def dl (c : V L) : V L → F2 := Pi.single c 1

/-- The syndrome of `ex v`: the defects `v` and `v + e_j`. -/
def D (v : V L) : V L → F2 := dl v + ∑ j, dl (v + ee j)

theorem H_ex (v : V L) : H (ex v) = D v := by
  funext c
  simp only [H, LinearMap.coe_mk, AddHom.coe_mk, ex, D, dl, Pi.add_apply, Finset.sum_apply]
  have h1 : ∀ w : V L, (Pi.single ((0 : Fin 2), v) (1 : F2) : Q L → F2) (1, w) = 0 := fun w => by
    simp
  simp only [h1, Finset.sum_const_zero, add_zero]
  congr 1
  · by_cases h : c = v <;> simp [h]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.single_apply, Prod.mk.injEq, true_and]
    congr 1
    apply propext
    constructor <;> intro h <;> [rw [← h]; rw [h]] <;> abel

/-- The error of a list of sites. -/
def err (l : List (V L)) : Q L → F2 := (l.map ex).sum

/-- The syndrome of a list of sites. -/
def syn (l : List (V L)) : V L → F2 := (l.map D).sum

theorem H_err (l : List (V L)) : H (err l) = syn l := by
  induction l with
  | nil => simp [err, syn]
  | cons v l ih =>
    simp only [err, syn, List.map_cons, List.sum_cons] at ih ⊢
    rw [map_add, H_ex, ih]

theorem syn_append (l l' : List (V L)) : syn (l ++ l') = syn l + syn l' := by
  simp [syn]

theorem err_append (l l' : List (V L)) : err (l ++ l') = err l + err l' := by
  simp [err]

/-- The shift `2 ^ p e_j`. -/
def sh (p : ℕ) (j : Fin 3) : V L := Pi.single j ((2 ^ p : ℕ) : ZMod L)

/-- **The order of the flips**. -/
def walk : ℕ → V L → List (V L)
  | 0, a => [a]
  | p + 1, a => walk p a ++ walk p (a + sh p 0) ++ walk p (a + sh p 1) ++ walk p (a + sh p 2)

/-- The pyramid of defects at `a` of size `2 ^ p`. -/
def pyr (p : ℕ) (a : V L) : V L → F2 := dl a + ∑ j, dl (a + sh p j)

theorem sh_succ (p : ℕ) (j : Fin 3) : (sh (p + 1) j : V L) = sh p j + sh p j := by
  simp only [sh, ← Pi.single_add]
  congr 1
  push_cast
  ring

theorem two_VF : (2 : V L → F2) = 0 := by
  funext c
  exact CharTwo.two_eq_zero

theorem ee_eq_sh (j : Fin 3) : (ee j : V L) = sh 0 j := by
  simp [ee, sh]

/-- **The syndrome of the walk is a pyramid.** -/
theorem syn_walk (p : ℕ) (a : V L) : syn (walk p a) = pyr p a := by
  induction p generalizing a with
  | zero =>
    simp only [walk, syn, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, D,
      pyr, ee_eq_sh]
  | succ p ih =>
    simp only [walk, syn_append, ih, pyr, Fin.sum_univ_three, sh_succ]
    have e : ∀ i j : Fin 3, (a + sh p i + sh p j : V L) = a + sh p j + sh p i := fun i j => by
      abel
    rw [e 1 0, e 2 0, e 2 1]
    simp only [← add_assoc]
    linear_combination (dl (a + sh p 0) + dl (a + sh p 1) + dl (a + sh p 2) +
      dl (a + sh p 0 + sh p 1) + dl (a + sh p 0 + sh p 2) + dl (a + sh p 1 + sh p 2)) * two_VF

/-! ### The number of defects along the walk -/

variable [NeZero L]

/-- The number of defects of a syndrome. -/
def nd (f : V L → F2) : ℕ := (univ.filter fun c => f c ≠ 0).card

theorem nd_add (f g : V L → F2) : nd (f + g) ≤ nd f + nd g := by
  refine (card_le_card fun c hc => ?_).trans (card_union_le _ _)
  simp only [mem_filter, mem_univ, true_and, mem_union, Pi.add_apply] at hc ⊢
  by_contra h
  push Not at h
  rw [h.1, h.2, add_zero] at hc
  exact hc rfl

theorem nd_dl (c : V L) : nd (dl c) ≤ 1 := by
  refine (card_le_card fun x hx => ?_).trans (card_singleton c).le
  simp only [mem_filter, mem_univ, true_and, dl, Pi.single_apply] at hx
  split_ifs at hx with h
  · exact mem_singleton.2 h
  · exact absurd rfl hx

theorem nd_four (c₀ c₁ c₂ c₃ : V L) : nd (dl c₀ + (dl c₁ + dl c₂ + dl c₃)) ≤ 4 := by
  have := nd_add (dl c₀) (dl c₁ + dl c₂ + dl c₃)
  have := nd_add (dl c₁ + dl c₂) (dl c₃)
  have := nd_add (dl c₁) (dl c₂)
  have := nd_dl c₀; have := nd_dl c₁; have := nd_dl c₂; have := nd_dl c₃
  omega

theorem nd_pyr (p : ℕ) (a : V L) : nd (pyr p a) ≤ 4 := by
  rw [pyr, Fin.sum_univ_three]
  exact nd_four _ _ _ _

theorem nd_D (v : V L) : nd (D v) ≤ 4 := by
  rw [D, Fin.sum_univ_three]
  exact nd_four _ _ _ _

/-- Every prefix of `l` has at most `B` defects and `l` at most `C`. -/
def Good (l : List (V L)) (B C : ℕ) : Prop :=
  (∀ k, nd (syn (l.take k)) ≤ B) ∧ nd (syn l) ≤ C

theorem Good.append {l l' : List (V L)} {B C B' C' : ℕ} (h : Good l B C) (h' : Good l' B' C') :
    Good (l ++ l') (max B (C + B')) (C + C') := by
  refine ⟨fun k => ?_, ?_⟩
  · rw [List.take_append, syn_append]
    by_cases hk : k ≤ l.length
    · rw [Nat.sub_eq_zero_of_le hk, List.take_zero]
      simp only [syn, List.map_nil, List.sum_nil, add_zero]
      exact (h.1 k).trans (le_max_left _ _)
    · rw [List.take_of_length_le (by omega)]
      exact (nd_add _ _).trans ((Nat.add_le_add h.2 (h'.1 _)).trans (le_max_right _ _))
  · rw [syn_append]
    exact (nd_add _ _).trans (Nat.add_le_add h.2 h'.2)

/-- **Along the walk there are at most `12 p + 4` defects.** -/
theorem good_walk (p : ℕ) (a : V L) : Good (walk p a) (12 * p + 4) 4 := by
  induction p generalizing a with
  | zero =>
    refine ⟨fun k => ?_, by rw [syn_walk]; exact nd_pyr _ _⟩
    rcases k with _ | k
    · simp [syn, nd]
    · simp only [walk, List.take_succ_cons, List.take_nil, syn, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero]
      exact nd_D a
  | succ p ih =>
    have h := ((((ih a).append (ih (a + sh p 0))).append (ih (a + sh p 1))).append
      (ih (a + sh p 2)))
    refine ⟨fun k => (h.1 k).trans ?_, by rw [syn_walk]; exact nd_pyr _ _⟩
    simp only [max_le_iff]
    omega

/-! ### The walk ends at a nontrivial logical operator -/

omit [NeZero L] in
/-- The sites of `walk p a` lie in the cube of side `2 ^ p` at `a`. -/
theorem mem_walk {p : ℕ} {a v : V L} (hv : v ∈ walk p a) :
    ∀ j, ∃ k < 2 ^ p, v j = a j + (k : ℕ) := by
  induction p generalizing a with
  | zero =>
    simp only [walk, List.mem_cons, List.not_mem_nil, or_false] at hv
    subst hv
    exact fun j => ⟨0, by norm_num, by simp⟩
  | succ p ih =>
    simp only [walk, List.mem_append] at hv
    have hs : ∀ i j, ∃ e ≤ 2 ^ p, (sh p i : V L) j = (e : ℕ) := fun i j => by
      by_cases h : j = i
      · subst h; exact ⟨2 ^ p, le_rfl, by simp [sh]⟩
      · exact ⟨0, by positivity, by simp [sh, h]⟩
    have shift : ∀ i, v ∈ walk p (a + sh p i) → ∀ j, ∃ k < 2 ^ (p + 1), v j = a j + (k : ℕ) := by
      intro i hv j
      obtain ⟨k, hk, e⟩ := ih hv j
      obtain ⟨e', he', e2⟩ := hs i j
      refine ⟨e' + k, by rw [pow_succ]; omega, ?_⟩
      rw [e, Pi.add_apply, e2]
      push_cast
      ring
    rcases hv with ((hv | hv) | hv) | hv
    · intro j
      obtain ⟨k, hk, e⟩ := ih hv j
      exact ⟨k, by rw [pow_succ]; omega, e⟩
    · exact shift 0 hv
    · exact shift 1 hv
    · exact shift 2 hv

/-- The parity of the first qubits of `y` in the plane `z = 0`. -/
def plane (y : Q L → F2) : F2 := ∑ v ∈ univ.filter (fun v : V L => v 2 = 0), y (0, v)

theorem plane_add (y y' : Q L → F2) : plane (y + y') = plane y + plane y' := by
  simp [plane, Finset.sum_add_distrib]

theorem plane_smul (c : F2) (y : Q L → F2) : plane (c • y) = c * plane y := by
  simp [plane, Finset.mul_sum]

theorem plane_ex (v : V L) : plane (ex v) = if v 2 = 0 then 1 else 0 := by
  simp only [plane, ex]
  by_cases h : v 2 = 0
  · rw [ite_eq_left h, Finset.sum_eq_single v]
    · simp
    · intro w _ hw
      exact Pi.single_eq_of_ne (by simp [hw]) _
    · intro hv
      exact absurd (by simpa using h) hv
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun w hw => ?_
    have : w ≠ v := fun e => h (e ▸ (mem_filter.1 hw).2)
    exact Pi.single_eq_of_ne (by simp [this]) _

/-- The number of sites of `l` in the plane `z = 0`, modulo `2`. -/
def cnt (l : List (V L)) : F2 := (l.map fun v => if v 2 = 0 then (1 : F2) else 0).sum

theorem plane_err (l : List (V L)) : plane (err l) = cnt l := by
  induction l with
  | nil => simp [plane, err, cnt]
  | cons v l ih =>
    simp only [err, cnt, List.map_cons, List.sum_cons] at ih ⊢
    rw [plane_add, plane_ex, ih]

omit [NeZero L] in
theorem cnt_append (l l' : List (V L)) : cnt (l ++ l') = cnt l + cnt l' := by
  simp [cnt]

omit [NeZero L] in
/-- **The walk meets the plane `z = 0` an odd number of times.** -/
theorem cnt_walk {p : ℕ} (hp : 2 ^ p ≤ L) {a : V L} (ha : a 2 = 0) : cnt (walk p a) = 1 := by
  induction p generalizing a with
  | zero => simp [walk, cnt, ha]
  | succ p ih =>
    have hp' : 2 ^ p ≤ L := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hp
    simp only [walk, cnt_append]
    rw [ih hp' ha, ih hp' (by simp [sh, ha]), ih hp' (by simp [sh, ha])]
    have h0 : cnt (walk p (a + sh p 2)) = 0 := by
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
      obtain ⟨k, hk, e⟩ := mem_walk hv 2
      have hv2 : v 2 ≠ 0 := by
        rw [e, Pi.add_apply, ha, zero_add, sh, Pi.single_eq_same, ← Nat.cast_add,
          Ne, ZMod.natCast_eq_zero_iff]
        intro hd
        have := Nat.le_of_dvd (by positivity) hd
        rw [pow_succ] at hp
        omega
      simp [hv2]
    rw [h0]
    decide

/-- The stabilizer generators meet the plane an even number of times. -/
theorem plane_stab (hL : 2 ≤ L) (n : V L) : plane (stab n) = 0 := by
  have hsmall : ∀ m : Fin 3 →₀ ℕ, (∀ j, m j ≤ 1) → ∀ v : V L, (rel n v = m ↔ v = n + toV m) :=
    fun m hm v => ⟨fun h => by rw [← h, add_toV_rel], fun h => by
      rw [h]; exact rel_add_toV fun j => by have := hm j; omega⟩
  let m₁ : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  let m₂ : Fin 3 →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 2 1
  let m₃ : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 2 1
  have hle : ∀ (i j : Fin 3), ∀ t, (Finsupp.single i 1 + Finsupp.single j 1 : Fin 3 →₀ ℕ) t ≤ 1 ∨
      i = j := fun i j t => by
    by_cases hij : i = j
    · exact Or.inr hij
    · left
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
      split_ifs <;> omega
  have hcoeff : ∀ v : V L, g3.coeff (rel n v) =
      (if v = n + toV 0 then 1 else 0) + (if v = n + toV m₁ then 1 else 0) +
      (if v = n + toV m₂ then 1 else 0) + (if v = n + toV m₃ then 1 else 0) := by
    intro v
    have h : g3.coeff (rel n v) = (if rel n v = 0 then 1 else 0) +
        (if rel n v = m₁ then 1 else 0) + (if rel n v = m₂ then 1 else 0) +
        (if rel n v = m₃ then 1 else 0) := by
      simp only [g3, XX_eq, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply]
      simp only [MvPolynomial.coeff_one, MvPolynomial.coeff_monomial, m₁, m₂, m₃, eq_comm]
    simp only [hsmall 0 (fun j => by simp) v,
      hsmall m₁ (fun t => (hle 0 1 t).resolve_right (by decide)) v,
      hsmall m₂ (fun t => (hle 1 2 t).resolve_right (by decide)) v,
      hsmall m₃ (fun t => (hle 0 2 t).resolve_right (by decide)) v] at h
    exact h
  simp only [plane, stab, Y0, hcoeff, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', mem_filter, mem_univ, true_and]
  have h2 : ∀ m : Fin 3 →₀ ℕ, (n + toV m : V L) 2 = n 2 + (m 2 : ZMod L) := fun m => rfl
  simp only [h2, m₁, m₂, m₃, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
  simp only [Fin.reduceEq, ite_false, ite_true, Finsupp.coe_zero, Pi.zero_apply]
  simp only [Nat.cast_zero, add_zero, zero_add, Nat.cast_one]
  generalize (if n 2 = 0 then (1 : F2) else 0) = a
  generalize (if n 2 + 1 = 0 then (1 : F2) else 0) = b
  revert a b
  decide

/-- **The plane is orthogonal to the stabilizers.** -/
theorem plane_S (hL : 2 ≤ L) {s : Q L → F2} (hs : s ∈ S) : plane s = 0 := by
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, rfl⟩ := hx
    exact plane_stab hL n
  | zero => simp [plane]
  | add x y _ _ hx hy => rw [plane_add, hx, hy, add_zero]
  | smul c x _ hx => rw [plane_smul, hx, mul_zero]

/-- **The energy barrier of the cubic code is at most `12 log₂ L + 4`** (Bravyi–Haah,
arXiv:1105.4159, the optimality of Theorem 1 for code 1, with the count `12 n + 4` in place of
`4 n + 4`): for `L = 2 ^ n`, some walk of single-qubit `X` errors from `0` to an error without
syndrome that is not a stabilizer passes only through errors with at most `12 n + 4` violated
generators. -/
theorem cubic_upper {n : ℕ} (hn : 1 ≤ n) (hL : L = 2 ^ n) :
    ∃ (y : ℕ → Q L → F2) (T : ℕ), y 0 = 0 ∧
      (∀ t < T, ∃ i, ∀ j, j ≠ i → y (t + 1) j = y t j) ∧ H (y T) = 0 ∧ y T ∉ S ∧
      ∀ t ≤ T, (univ.filter fun c => H (y t) c ≠ 0).card ≤ 12 * n + 4 := by
  have hL2 : 2 ≤ L := by
    rw [hL]; exact le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hn)
  set l := walk n (0 : V L)
  refine ⟨fun t => err (l.take t), l.length, by simp [err], fun t ht => ?_, ?_, ?_,
    fun t _ => ?_⟩
  · refine ⟨(0, l[t]), fun j hj => ?_⟩
    simp only
    rw [List.take_add_one, List.getElem?_eq_getElem ht, Option.toList_some, err_append]
    simp only [err, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Pi.add_apply, ex, Pi.single_apply, ite_eq_right hj, add_zero]
  · simp only [List.take_length]
    rw [H_err, syn_walk, pyr]
    have hsh : ∀ j, (sh n j : V L) = 0 := fun j => by
      simp only [sh]
      rw [← hL, ZMod.natCast_self, Pi.single_zero]
    simp only [hsh, add_zero, Fin.sum_univ_three]
    linear_combination (dl (0 : V L) + dl 0) * two_VF
  · simp only [List.take_length]
    intro hS
    have h1 := plane_S hL2 hS
    rw [plane_err, cnt_walk (by rw [hL]) rfl] at h1
    exact one_ne_zero h1
  · rw [H_err]
    exact (good_walk n 0).1 t

/-! ### The energy barrier is of order `log L` -/

variable (L) in
/-- Some walk of single-qubit `X` errors from `0` to an error without syndrome that is not a
stabilizer passes only through errors with at most `e` violated generators. -/
def BarrierLE (e : ℕ) : Prop :=
  ∃ (y : ℕ → Q L → F2) (T : ℕ), y 0 = 0 ∧ (∀ t < T, ∃ i, ∀ j, j ≠ i → y (t + 1) j = y t j) ∧
    H (y T) = 0 ∧ y T ∉ S ∧ ∀ t ≤ T, (univ.filter fun c => H (y t) c ≠ 0).card ≤ e

variable (L) in
/-- **The energy barrier of the `X` logical operators of the cubic code** (Bravyi–Haah,
arXiv:1105.4159; the same notion as Zhao's `Δ` for classical codes): the least `e` such that some
walk reaches a nontrivial logical operator through errors with at most `e` violated generators. -/
noncomputable def barrierX : ℕ := sInf {e | BarrierLE L e}

/-- **The energy barrier of the cubic code is of order `log L`**: for `L = 2 ^ n ≥ 128`, it lies
strictly above `log₂₀ L - 1` and is at most `12 log₂ L + 4`. -/
theorem cubic_barrier_theta {n : ℕ} (hn : 7 ≤ n) (hL : L = 2 ^ n) :
    Real.logb 20 L - 1 < barrierX L ∧ barrierX L ≤ 12 * n + 4 := by
  have hup : BarrierLE L (12 * n + 4) := cubic_upper (by omega) hL
  have hmem : BarrierLE L (barrierX L) := Nat.sInf_mem (s := {e | BarrierLE L e}) ⟨_, hup⟩
  refine ⟨?_, Nat.sInf_le hup⟩
  obtain ⟨y, T, h0, hstep, hlog, hnt, hen⟩ := hmem
  have h100 : 100 ≤ L := by
    rw [hL]
    exact le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hn)
  set P := Nat.log 20 (L / 100) with hPdef
  have h1 : 20 ^ P ≤ L / 100 := Nat.pow_log_le_self 20 (by omega)
  have h2 : L / 100 < 20 ^ (P + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  obtain ⟨t, ht, hc⟩ := cubic_barrier_X h0 hstep hlog hnt (P := P) (by omega)
  have hc' := hc.trans (hen t ht)
  have h3 : L < 20 ^ (P + 3) := by
    rw [pow_add]
    omega
  have h4 : Real.logb 20 L < P + 3 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by exact_mod_cast (show 0 < L by omega))]
    rw [show ((P : ℝ) + 3) = ((P + 3 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    exact_mod_cast h3
  have h5 : ((P + 2 : ℕ) : ℝ) ≤ barrierX L := by exact_mod_cast hc'
  push_cast at h5
  linarith

end Cubic

end RGDecoder
