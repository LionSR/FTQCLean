/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.FieldTheory.ChevalleyWarning

/-!
# The Davenport constant

The *Davenport constant* `D(G)` of a finite abelian group `G` is the least `n` such that every
sequence of `n` elements of `G` has a nonempty subsequence with sum zero.

* `D(G) ≤ |G|`: among the `|G| + 1` prefix sums of a sequence of length `|G|`, two agree.
* `D(ℤ/n) = n`: the sequence of `n - 1` ones has no zero-sum subsequence.
* **Olson (1969).** `D((ℤ/p)^r) = r (p - 1) + 1` for a prime `p`. For the upper bound, given
  `a₁, …, aₘ ∈ (ℤ/p)^r` with `m > r (p - 1)`, the `r` polynomials `∑_j a_j i X_j ^ (p - 1)` have
  total degree `r (p - 1) < m`. By Chevalley–Warning the number of common zeros is divisible by
  `p`, so there is a common zero `x ≠ 0`, and `{j | x_j ≠ 0}` is a zero-sum subsequence. For the
  lower bound, take each unit vector `p - 1` times.

## Main results

* `Davenport.zeroSum_of_card_le`: every sequence of length `≥ |G|` has a zero-sum subsequence.
* `Davenport.zeroSum_elementary`: Olson's upper bound for `(ℤ/p)^r`.
* `Davenport.davenport_zmod`: `D(ℤ/n) = n`.
* `Davenport.davenport_elementary`: `D((ℤ/p)^r) = r (p - 1) + 1`.

## References

* J. E. Olson, *A combinatorial problem on finite Abelian groups I*, J. Number Theory 1 (1969),
  8–10.
-/

open Finset MvPolynomial

namespace Davenport

variable (G : Type*) [AddCommGroup G]

/-- Every sequence of `n` elements of `G` has a nonempty zero-sum subsequence. -/
def ZeroSum (n : ℕ) : Prop := ∀ a : Fin n → G, ∃ J : Finset (Fin n), J.Nonempty ∧ ∑ j ∈ J, a j = 0

variable {G}

lemma ZeroSum.mono {n n' : ℕ} (h : ZeroSum G n) (hn : n ≤ n') : ZeroSum G n' := by
  intro a
  obtain ⟨J, hJ, hs⟩ := h (a ∘ Fin.castLE hn)
  refine ⟨J.map (Fin.castLEEmb hn), hJ.map, ?_⟩
  rw [sum_map]
  exact hs

/-- **Prefix sums.** A sequence of at least `|G|` elements of `G` has a nonempty zero-sum
subsequence, formed by consecutive terms. -/
theorem zeroSum_of_card_le [Fintype G] {n : ℕ} (hn : Fintype.card G ≤ n) : ZeroSum G n := by
  classical
  intro a
  let f : Fin (n + 1) → G := fun k => ∑ j ∈ univ.filter (fun j : Fin n => j.val < k.val), a j
  obtain ⟨k, l, hkl, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp; omega)
  wlog hlt : k < l generalizing k l
  · exact this l k hkl.symm hf.symm (lt_of_le_of_ne (not_lt.1 hlt) hkl.symm)
  refine ⟨univ.filter fun j : Fin n => k.val ≤ j.val ∧ j.val < l.val,
    ⟨⟨k.val, by omega⟩, mem_filter.2 ⟨mem_univ _, le_rfl, hlt⟩⟩, ?_⟩
  have hsplit : univ.filter (fun j : Fin n => j.val < l.val) =
      univ.filter (fun j : Fin n => j.val < k.val) ∪
        univ.filter fun j : Fin n => k.val ≤ j.val ∧ j.val < l.val := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_union]
    omega
  have hdisj : Disjoint (univ.filter (fun j : Fin n => j.val < k.val))
      (univ.filter fun j : Fin n => k.val ≤ j.val ∧ j.val < l.val) := by
    rw [disjoint_filter]
    intro j _ h1 h2
    omega
  have : f l = f k + ∑ j ∈ univ.filter (fun j : Fin n => k.val ≤ j.val ∧ j.val < l.val), a j := by
    simp only [f]
    rw [hsplit, sum_union hdisj]
  rw [← hf] at this
  exact add_eq_left.1 this.symm

/-- The sequence of `n - 1` ones in `ℤ/n` has no nonempty zero-sum subsequence. -/
theorem not_zeroSum_zmod (n : ℕ) : ¬ZeroSum (ZMod n) (n - 1) := by
  intro h
  obtain ⟨J, hJ, hs⟩ := h fun _ => 1
  rw [sum_const, nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at hs
  have h1 := card_pos.2 hJ
  have h2 : #J ≤ n - 1 := by simpa using card_le_univ J
  exact absurd (Nat.le_of_dvd h1 hs) (by omega)

section Olson

variable {p : ℕ} [Fact p.Prime] {r m : ℕ}

/-- The polynomials `∑_j a_j i X_j ^ (p - 1)`. -/
noncomputable def poly (a : Fin m → Fin r → ZMod p) (i : Fin r) :
    MvPolynomial (Fin m) (ZMod p) :=
  ∑ j, a j i • X j ^ (p - 1)

lemma totalDegree_poly_le (a : Fin m → Fin r → ZMod p) (i : Fin r) :
    (poly a i).totalDegree ≤ p - 1 :=
  totalDegree_finsetSum_le fun _ _ => (totalDegree_smul_le _ _).trans (totalDegree_X_pow _ _).le

/-- **Olson.** Every sequence of more than `r (p - 1)` elements of `(ℤ/p)^r` has a nonempty
zero-sum subsequence. -/
theorem zeroSum_elementary (hm : r * (p - 1) < m) : ZeroSum (Fin r → ZMod p) m := by
  intro a
  have hsum : ∑ i, (poly a i).totalDegree < Fintype.card (Fin m) := by
    calc ∑ i, (poly a i).totalDegree ≤ ∑ _i : Fin r, (p - 1) :=
          sum_le_sum fun i _ => totalDegree_poly_le a i
      _ = r * (p - 1) := by simp
      _ < Fintype.card (Fin m) := by simpa using hm
  have hpN : p ∣ Fintype.card {x : Fin m → ZMod p // ∀ i, eval x (poly a i) = 0} := by
    convert char_dvd_card_solutions_of_fintype_sum_lt p hsum
  let zero_sol : {x : Fin m → ZMod p // ∀ i, eval x (poly a i) = 0} :=
    ⟨0, fun i => by simp [poly, (Fact.out : p.Prime).one_lt, tsub_eq_zero_iff_le]⟩
  have hN₀ := Fintype.card_pos_iff.2 ⟨zero_sol⟩
  obtain ⟨x, hx⟩ := Fintype.exists_ne_of_one_lt_card
    ((Fact.out : p.Prime).one_lt.trans_le (Nat.le_of_dvd hN₀ hpN)) zero_sol
  refine ⟨univ.filter fun j => x.val j ≠ 0, ?_, ?_⟩
  · rw [← Subtype.coe_ne_coe, Function.ne_iff] at hx
    obtain ⟨j, hj⟩ := hx
    exact ⟨j, mem_filter.2 ⟨mem_univ _, hj⟩⟩
  · funext i
    rw [Finset.sum_apply, Pi.zero_apply]
    simpa [poly, ZMod.pow_card_sub_one, sum_filter] using x.property i

/-- **Olson, lower bound.** Taking each unit vector `p - 1` times gives `r (p - 1)` elements of
`(ℤ/p)^r` with no nonempty zero-sum subsequence. -/
theorem sum_single_ne_zero {J : Finset (Fin r × Fin (p - 1))} (hJ : J.Nonempty) :
    ∑ j ∈ J, (Pi.single j.1 1 : Fin r → ZMod p) ≠ 0 := by
  classical
  intro hs
  obtain ⟨j₀, hj₀⟩ := hJ
  have h := congrFun hs j₀.1
  rw [Finset.sum_apply, Pi.zero_apply] at h
  simp only [Pi.single_apply] at h
  rw [sum_boole, ZMod.natCast_eq_zero_iff] at h
  have hpos : 0 < #(J.filter fun j => j₀.1 = j.1) := card_pos.2 ⟨j₀, mem_filter.2 ⟨hj₀, rfl⟩⟩
  have hle : #(J.filter fun j => j₀.1 = j.1) ≤ p - 1 := by
    calc #(J.filter fun j => j₀.1 = j.1) ≤ #((J.filter fun j => j₀.1 = j.1).image Prod.snd) := by
          refine (card_image_of_injOn fun x hx y hy hxy => ?_).ge
          have hx := (mem_filter.1 hx).2
          have hy := (mem_filter.1 hy).2
          exact Prod.ext (hx.symm.trans hy) hxy
      _ ≤ #(univ : Finset (Fin (p - 1))) := card_le_univ _
      _ = p - 1 := by simp
  have := Nat.le_of_dvd hpos h
  have := (Fact.out : p.Prime).one_lt
  omega

theorem not_zeroSum_elementary : ¬ZeroSum (Fin r → ZMod p) (r * (p - 1)) := by
  intro h
  let e := (finProdFinEquiv (m := r) (n := p - 1)).symm
  obtain ⟨J, hJ, hs⟩ := h fun k => Pi.single (e k).1 1
  refine sum_single_ne_zero (hJ.map (f := e.toEmbedding)) ?_
  rw [sum_map]
  exact hs

end Olson

variable (G) in
/-- The Davenport constant of a finite abelian group. -/
noncomputable def davenport [Fintype G] : ℕ := by
  classical
  exact Nat.find (⟨Fintype.card G, zeroSum_of_card_le le_rfl⟩ : ∃ n, ZeroSum G n)

lemma davenport_eq [Fintype G] {n : ℕ} (h : ZeroSum G n) (h' : ¬ZeroSum G (n - 1))
    (hn : 0 < n) : davenport G = n := by
  classical
  unfold davenport
  rw [Nat.find_eq_iff]
  exact ⟨h, fun k hk hk' => h' (hk'.mono (by omega))⟩

/-- **`D(ℤ/n) = n`.** -/
theorem davenport_zmod (n : ℕ) [NeZero n] : davenport (ZMod n) = n :=
  davenport_eq (zeroSum_of_card_le (by simp)) (not_zeroSum_zmod n) (NeZero.pos n)

/-- **Olson.** `D((ℤ/p)^r) = r (p - 1) + 1`. -/
theorem davenport_elementary (p r : ℕ) [Fact p.Prime] :
    davenport (Fin r → ZMod p) = r * (p - 1) + 1 :=
  davenport_eq (zeroSum_elementary (Nat.lt_succ_self _)) (by simpa using not_zeroSum_elementary)
    (Nat.succ_pos _)

end Davenport
