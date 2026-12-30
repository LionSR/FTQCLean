/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/

import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equal moments with disjoint dilates about a common origin

We need several copies of the same signed set of integers. They
must coincide at the origin but nowhere else. Choose all candidate
positions on a digit sphere before looking for a collision of
moment vectors. This keeps dilates disjoint even though we do not
know in advance which point will play the role of the origin.

For the sphere argument see Behrend (1946) and Shapira,
*Behrend-Type Constructions for Sets of Linear Equations*, Thm. 1.
The equal-moments pigeonhole argument is classical, see Borwein
and Mossinghoff, *Polynomials with Height 1 and Prescribed
Vanishing at 1*, (2) and the discussion on pp. 1–2.
-/

open Finset

namespace SeparatedMoments

variable {r d n k l N : ℕ}

/-- No nontrivial weighted three-term progression with total
weight at most n, simultaneously for all positive weights. -/
def Avoids (n : ℕ) (s : Finset ℕ) :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, ∀ p q : ℕ,
    0 < p → 0 < q → p + q ≤ n → p * x + q * y = (p + q) * z → x = y

private theorem convex {x y z : Fin r → ℕ}
    (hx : x ∈ Behrend.sphere r d k) (hy : y ∈ Behrend.sphere r d k)
    (hz : z ∈ Behrend.sphere r d k) {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (h : p • x + q • y = (p + q) • z) : x = y := by
  have hs (a : Fin r → ℕ) (ha : a ∈ Behrend.sphere r d k) :
      ∑ i, (a i : ℤ) ^ 2 = k := by
    exact_mod_cast (mem_filter.mp ha).2
  have he (i : Fin r) :
      (p : ℤ) * x i + (q : ℤ) * y i = ((p : ℤ) + q) * z i := by
    have ho := congrFun h i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ho
    exact_mod_cast ho
  have ha : ∑ i, (p : ℤ) * q * ((x i : ℤ) - y i) ^ 2 = 0 := by
    calc
      _ = ∑ i, ((p : ℤ) * (p + (q : ℤ)) * (x i : ℤ) ^ 2 +
          q * (p + (q : ℤ)) * (y i : ℤ) ^ 2 - ((p : ℤ) + q) ^ 2 * (z i : ℤ) ^ 2) := by
        refine sum_congr rfl fun i _ => ?_
        rw [← mul_pow, ← he]
        ring
      _ = 0 := by
        rw [sum_sub_distrib, sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.mul_sum, hs x hx, hs y hy, hs z hz]
        ring
  funext i
  have hi := (sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).mp ha i (mem_univ i)
  have hpq : 0 < (p : ℤ) * q := by positivity
  exact_mod_cast sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hi).resolve_left hpq.ne'))

private theorem digit_bound {x : Fin r → ℕ} (h : ∀ i, x i < d) :
    Behrend.map d x < d ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Behrend.map_succ', pow_succ]
    have ht := Nat.mul_le_mul_right d (ih (x := x ∘ Fin.succ) (fun _ => h _))
    change (Behrend.map d (x ∘ Fin.succ) + 1) * d ≤ _ at ht
    rw [Nat.succ_mul] at ht
    have := h 0
    omega

private theorem digit_sphere :
    Avoids n ((Behrend.sphere r d k).image (Behrend.map (n * d))) := by
  intro a ha b hb c hc p q hp hq hpq he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hc
  have hb (u v : Fin r → ℕ) (hu : u ∈ Behrend.sphere r d k)
      (hv : v ∈ Behrend.sphere r d k) (i : Fin r) :
      (p • u + q • v) i < n * d := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hi := Nat.mul_lt_mul_of_pos_left
      (Behrend.mem_box.mp (Behrend.sphere_subset_box hu) i) hp
    have hj := Nat.mul_lt_mul_of_pos_left
      (Behrend.mem_box.mp (Behrend.sphere_subset_box hv) i) hq
    exact (Nat.add_lt_add hi hj).trans_le (by rw [← add_mul]; gcongr)
  have hz' : ∀ i, ((p + q) • z) i < n * d := by
    rw [add_smul]
    exact hb _ _ hz hz
  have h : p • x + q • y = (p + q) • z := by
    apply Behrend.map_injOn (hb _ _ hx hy) hz'
    simpa only [map_add, map_nsmul, smul_eq_mul] using he
  exact congrArg _ (convex hx hy hz hp hq h)

theorem pool (hn : 0 < n) (hd : 0 < d) (h : (r + 2) * N ≤ d ^ r) :
    ∃ s : Finset ℕ, s.card = N ∧ (∀ x ∈ s, x < (n * d) ^ (r + 2)) ∧ Avoids n s := by
  obtain ⟨k,hk⟩ := Behrend.exists_large_sphere (r + 2) d
  let b := Behrend.sphere (r + 2) d k
  have hs : N ≤ b.card := by
    have h₁ : d ^ (r + 2) ≤ b.card * ((r + 2) * d ^ 2) := by
      exact_mod_cast (div_le_iff₀ (by positivity)).mp hk
    rw [pow_add, ← mul_assoc] at h₁
    rw [Nat.mul_comm (r + 2)] at h
    exact Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_right
      ((Nat.mul_le_mul_right (d ^ 2) h).trans h₁) (by positivity)) (by omega)
  have hx (x) (h : x ∈ b) (i) : x i < n * d :=
    (Behrend.mem_box.mp (Behrend.sphere_subset_box h) i).trans_le (Nat.le_mul_of_pos_left d hn)
  have hc : N ≤ (b.image (Behrend.map (n * d))).card := by
    rw [card_image_of_injOn (Behrend.map_injOn.mono (fun x h => hx x h))]
    exact hs
  obtain ⟨s,hs',hs''⟩ := exists_subset_card_eq hc
  refine ⟨s,hs'',?_,?_⟩
  · intro x h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (hs' h)
    exact digit_bound (hx y hy)
  · exact fun x h y h' z h'' => digit_sphere x (hs' h) y (hs' h') z (hs' h'')

private theorem Avoids.excludes {s : Finset ℕ} (h : Avoids n s) {a x y p q : ℕ}
    (ha : a ∈ s) (hx : x ∈ s) (hy : y ∈ s) (hla : a < x) (hlb : a < y)
    (hp : 0 < p) (hpq : p < q) (hq : q ≤ n)
    (he : p * (x - a) = q * (y - a)) : False := by
  have hw : p * x + (q - p) * a = (p + (q - p)) * y := by
    have hx' := congrArg (p * ·) (Nat.sub_add_cancel hla.le)
    have hy' := congrArg (q * ·) (Nat.sub_add_cancel hlb.le)
    have hz := congrArg (· * a) (Nat.add_sub_of_le hpq.le)
    rw [Nat.add_sub_of_le hpq.le]
    simp only [Nat.mul_add, Nat.add_mul] at hx' hy' hz
    omega
  exact hla.ne' (h x hx a ha y hy p (q - p) hp (by omega) (by omega) hw)

/-- Any point may serve as origin. The positive distances from it,
dilated by each of the first n integers, all remain distinct. -/
theorem Avoids.separate {s : Finset ℕ} (h : Avoids n s) {a x y : ℕ}
    (ha : a ∈ s) (hx : x ∈ s) (hy : y ∈ s) (hla : a < x) (hlb : a < y)
    (i j : Fin n) (he : (i.val + 1) * (x - a) = (j.val + 1) * (y - a)) :
    i = j ∧ x = y := by
  rcases lt_trichotomy (i.val + 1) (j.val + 1) with hi | hi | hi
  · exact False.elim (h.excludes ha hx hy hla hlb (by omega) hi j.isLt he)
  · have hij : i = j := Fin.ext (by omega)
    subst j
    have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < i.val + 1) he
    exact ⟨rfl, by omega⟩
  · exact False.elim (h.excludes ha hy hx hlb hla (by omega) hi i.isLt he.symm)

def count (k l : ℕ) := (l * k + 1) * k + 1

def Equal (k : ℕ) (u v : Finset ℕ) :=
  ∀ j < k, ∑ x ∈ u, x ^ j = ∑ x ∈ v, x ^ j

open Polynomial in
/-- Equal moments also cancel after an arbitrary affine change of
coordinates. This permits a different origin for every use of a set. -/
theorem Equal.affine {u v : Finset ℕ} (he : Equal k u v)
    {R : Type*} [CommSemiring R] (p : R[X]) (hp : p.degree < k) (x y : R) :
    ∑ i ∈ u, p.eval (x + y * i) = ∑ i ∈ v, p.eval (x + y * i) := by
  by_cases hz : p = 0
  · simp [hz]
  let a := C x + C y * X
  let b := p.comp a
  have ha : a.natDegree ≤ 1 := by
    unfold a
    refine (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans ?_))
    rw [natDegree_C, zero_add]
    exact natDegree_X_le
  have hb : b.natDegree < k := by
    refine natDegree_comp_le.trans_lt ?_
    refine (Nat.mul_le_mul_left _ ha).trans_lt ?_
    rw [Nat.mul_one]
    exact (natDegree_lt_iff_degree_lt hz).mpr hp
  have hq (s : Finset ℕ) :
      (∑ i ∈ s, p.eval (x + y * i)) =
        ∑ j ∈ range k, b.coeff j * ((∑ i ∈ s, i ^ j : ℕ) : R) := by
    calc
      _ = ∑ i ∈ s, b.eval (i : R) :=
        sum_congr rfl fun i _ => by simp [b, a, eval_comp]
      _ = _ := by
        simp only [eval_eq_sum_range' hb, Nat.cast_sum, Nat.cast_pow, Finset.mul_sum]
        rw [sum_comm]
  rw [hq, hq]
  exact sum_congr rfl fun j hj => by rw [he j (mem_range.mp hj)]

private theorem collide {s : Finset ℕ} (hs : s.card = count k l) (hb : ∀ x ∈ s, x < 2 ^ l) :
    ∃ u ⊆ s, ∃ v ⊆ s, u ≠ v ∧ Equal k u v := by
  let f := fun (a : Finset ℕ) (j : Fin k) => ∑ x ∈ a, x ^ j.val
  have hc : (Behrend.box k (2 ^ (l * k + 1))).card < s.powerset.card := by
    rw [Behrend.card_box, card_powerset, ← pow_mul, hs, count]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hf : Set.MapsTo f s.powerset (Behrend.box k (2 ^ (l * k + 1))) := by
    intro a ha
    have has : a ⊆ s := mem_powerset.mp ha
    have hcard : a.card ≤ 2 ^ l := by
      rw [← card_range (2 ^ l)]
      exact card_le_card fun x hx => mem_range.mpr (hb x (has hx))
    refine Behrend.mem_box.mpr (fun j => ?_)
    calc
      _ ≤ ∑ _x ∈ a, (2 ^ l) ^ j.val :=
        sum_le_sum fun x hx => Nat.pow_le_pow_left (hb x (has hx)).le _
      _ = a.card * (2 ^ l) ^ j.val := by simp
      _ ≤ (2 ^ l) ^ (j.val + 1) := by rw [pow_succ']; gcongr
      _ ≤ (2 ^ l) ^ k := Nat.pow_le_pow_right (by positivity) j.isLt
      _ < _ := by rw [← pow_mul]; exact Nat.pow_lt_pow_right (by decide) (by omega)
  obtain ⟨u,hu,v,hv,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc hf
  exact ⟨u,mem_powerset.mp hu,v,mem_powerset.mp hv,hne,fun j hj => congrFun he ⟨j,hj⟩⟩

private theorem prune {u v : Finset ℕ} (he : Equal k u v) :
    Equal k (u \ v) (v \ u) := by
  exact fun j hj => sum_sdiff_eq_sum_sdiff_iff.mpr (he j hj)

/-- Two disjoint subsets with the same first k moments, including
the zeroth moment. The left set contains the smallest point. -/
theorem choose {s : Finset ℕ} (hs : s.card = count k l) (hb : ∀ x ∈ s, x < 2 ^ l) :
    ∃ u v : Finset ℕ, ∃ a ∈ u, Disjoint u v ∧ u ∪ v ⊆ s ∧
      (∀ x ∈ u ∪ v, a ≤ x) ∧ Equal k u v := by
  obtain ⟨x,hx,y,hy,hne,he⟩ := collide hs hb
  let u := x \ y
  let v := y \ x
  have hd : Disjoint u v :=
    disjoint_left.mpr fun _ h g => (mem_sdiff.mp h).2 (mem_sdiff.mp g).1
  have hu : u ∪ v ⊆ s := union_subset (sdiff_subset.trans hx) (sdiff_subset.trans hy)
  have hn : (u ∪ v).Nonempty := by
    by_contra h
    apply hne
    ext j
    exact ⟨fun h₁ => Classical.byContradiction fun h₂ =>
      h ⟨j,mem_union_left _ (mem_sdiff.mpr ⟨h₁,h₂⟩)⟩,
      fun h₂ => Classical.byContradiction fun h₁ =>
      h ⟨j,mem_union_right _ (mem_sdiff.mpr ⟨h₂,h₁⟩)⟩⟩
  have hh : Equal k u v := prune he
  let a := (u ∪ v).min' hn
  have hmin : ∀ z ∈ u ∪ v, a ≤ z := fun _ h => min'_le _ _ h
  rcases mem_union.mp (min'_mem _ hn) with h | h
  · exact ⟨u,v,a,h,hd,hu,hmin,hh⟩
  · refine ⟨v,u,a,h,hd.symm,?_,?_,fun j hj => (hh j hj).symm⟩ <;>
      rwa [union_comm]

/-- Each resulting coordinate is strictly below 2^l. The bound
counts both signs of every nonzero coefficient, including the origin. -/
theorem separate (hn : 0 < n) (hd : 0 < d) (h : (r + 2) * count k l ≤ d ^ r)
    (hb : (n * d) ^ (r + 2) ≤ 2 ^ l) :
    ∃ u v : Finset ℕ, ∃ a ∈ u, Disjoint u v ∧ (u ∪ v).card ≤ count k l ∧
      (∀ x ∈ u ∪ v, a ≤ x ∧ x < 2 ^ l) ∧ Equal k u v ∧ Avoids n (u ∪ v) := by
  obtain ⟨s,hs,hx,ha⟩ := pool hn hd h
  obtain ⟨u,v,a,hu,huv,hsu,hmin,he⟩ := choose hs fun x h => (hx x h).trans_le hb
  exact ⟨u,v,a,hu,huv,(card_le_card hsu).trans_eq hs,
    fun x h => ⟨hmin x h, (hx x (hsu h)).trans_le hb⟩,he,
    fun x h y h' z h'' => ha x (hsu h) y (hsu h') z (hsu h'')⟩

/-- Number of bits for one digit in the sphere construction. -/
def size (n k : ℕ) := max (Nat.clog 2 n) (Nat.sqrt (2 * Nat.clog 2 k) + 4)

/-- Coordinate length in bits. -/
def bits (n k : ℕ) := (Nat.clog 2 n + size n k) * (size n k + 2)

theorem count_le (l : ℕ) (hk : 0 < k) : count k l ≤ (l + 2) * k ^ 2 := by
  unfold count
  nlinarith

private theorem overhead (c r : ℕ) (hr : 4 ≤ r) (hc : c ≤ r) :
    (r + 2) * ((c + r) * (r + 2) + 2) ≤ 2 ^ (3 * r + 1) := by
  have h : r + 2 ≤ 2 ^ r := by
    clear hc
    induction r, hr using Nat.le_induction with
    | base => decide
    | succ i h ih =>
      rw [pow_succ]
      omega
  calc
    _ ≤ 2 * (r + 2) ^ 3 := by
      have h' : c + r ≤ 2 * r := by omega
      have hh := Nat.mul_le_mul_right (r + 2) h'
      refine (Nat.mul_le_mul_left (r + 2) (Nat.add_le_add_right hh 2)).trans ?_
      nlinarith
    _ ≤ 2 * (2 ^ r) ^ 3 := by gcongr
    _ = _ := by rw [← pow_mul, Nat.mul_comm r, pow_succ']

theorem capacity (n : ℕ) (hk : 0 < k) :
    (size n k + 2) * count k (bits n k) ≤ (2 ^ size n k) ^ size n k := by
  let r := size n k
  let l := Nat.clog 2 k
  have ha : Nat.sqrt (2 * l) + 4 ≤ r := le_max_right _ _
  have hh : Nat.clog 2 n ≤ r := le_max_left _ _
  have hb := count_le (bits n k) hk
  have hm : 3 * r + 1 + l * 2 ≤ r * r := by
    have ht := Nat.lt_succ_sqrt' (2 * l)
    have he := Nat.pow_le_pow_left (show Nat.sqrt (2 * l) + 1 + 3 ≤ r by omega) 2
    nlinarith
  have hp : k ≤ 2 ^ l := Nat.le_pow_clog (by decide) _
  refine (Nat.mul_le_mul_left _ hb).trans ?_
  rw [← mul_assoc]
  refine (Nat.mul_le_mul (overhead _ _ (by omega) hh) (Nat.pow_le_pow_left hp _)).trans ?_
  rw [← pow_mul, ← pow_add, ← pow_mul]
  exact Nat.pow_le_pow_right (by decide) hm

/-- For every order and number of dilates. -/
theorem exists_pair (hn : 0 < n) (hk : 0 < k) :
    let l := bits n k
    ∃ u v : Finset ℕ, ∃ a ∈ u, Disjoint u v ∧ (u ∪ v).card ≤ count k l ∧
      (∀ x ∈ u ∪ v, a ≤ x ∧ x < 2 ^ l) ∧ Equal k u v ∧ Avoids n (u ∪ v) := by
  refine separate hn (by positivity) (capacity n hk) ?_
  rw [bits, pow_mul, pow_add 2 (Nat.clog 2 n)]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) n)) _

/-- For fixed n the leading term is twice log₂(k). -/
theorem bits_le (n k : ℕ) :
    let c := Nat.clog 2 n
    let l := Nat.clog 2 k
    bits n k ≤ 2 * l + ((c + 10) * Nat.sqrt (2 * l) + 2 * c * (c + 3) + 24) := by
  have hs := Nat.sqrt_le' (2 * Nat.clog 2 k)
  dsimp only [bits, size]
  rcases le_total (Nat.clog 2 n) (Nat.sqrt (2 * Nat.clog 2 k) + 4) with h | h
  · rw [max_eq_right h]
    nlinarith
  · rw [max_eq_left h]
    nlinarith

end SeparatedMoments
