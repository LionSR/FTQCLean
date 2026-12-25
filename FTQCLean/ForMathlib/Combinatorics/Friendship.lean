/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.HoffmanSingleton

/-!
# The friendship theorem

**Theorem** (`Friendship.exists_politician`, Erdős–Rényi–Sós). In a finite nonempty graph in
which every two distinct vertices have exactly one common neighbour, some vertex is adjacent to
all others. (The graph is then a windmill: triangles sharing a common vertex.)

**Proof.**

* *Non-adjacent vertices have equal degree* (`Friendship.degree_le_of_not_adj`): for
  `u ≁ v`, sending a neighbour `w` of `u` to the common neighbour of `w` and `v` is injective,
  since two neighbours of `u` with the same image would have two common neighbours.
* *Without a universal vertex the graph is regular* (`Friendship.degree_eq`): if
  `deg u ≠ deg v`, every other vertex is adjacent to `u` or `v`; with `w` the common neighbour of
  `u` and `v`, one of `u`, `v` differs in degree from `w`, and this forces it to be universal.
* *Regular friendship graphs are triangles.* For degree `k`, `A² = (k - 1) I + J`, so
  `n = k² - k + 1`. With `E = J / n`, `F = I - E` and `B = A - k E`, `B² = (k - 1) F`,
  `B F = B` and `tr B = -k`. For `t = √(k - 1)`, `(F ± B / t) / 2` are idempotent, so their traces
  are natural numbers and `k / t ∈ ℤ`. Then `k - 1 = s²` with `s ∣ k`, so `s = 1`, `k = 2` and
  `n = 3`: a triangle, which has a universal vertex after all.

The spectral step uses the trace-of-idempotents argument of `HoffmanSingleton` instead of
eigenvalue multiplicities.

## References

* P. Erdős, A. Rényi and V. T. Sós, *On a problem of graph theory*, Studia Sci. Math. Hungar. 1
  (1966).
* M. Aigner and G. M. Ziegler, *Proofs from THE BOOK*, Ch. 44.
-/

open Finset Matrix SimpleGraph HoffmanSingleton

namespace Friendship

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The friendship condition. -/
def IsFriendship : Prop :=
  ∀ u v, u ≠ v → #(G.neighborFinset u ∩ G.neighborFinset v) = 1

variable {G}

theorem two_le_of_mem {u v a b : V} (hab : a ≠ b) (ha : a ∈ G.neighborFinset u ∩ G.neighborFinset v)
    (hb : b ∈ G.neighborFinset u ∩ G.neighborFinset v) :
    2 ≤ #(G.neighborFinset u ∩ G.neighborFinset v) := by
  have : ({a, b} : Finset V) ⊆ G.neighborFinset u ∩ G.neighborFinset v := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
  have h := card_le_card this
  rwa [card_pair hab] at h

/-- **Non-adjacent vertices: `deg u ≤ deg v`.** -/
theorem degree_le_of_not_adj (hG : IsFriendship G) {u v : V} (hn : ¬ G.Adj u v) :
    G.degree u ≤ G.degree v := by
  have hwv : ∀ w ∈ G.neighborFinset u, w ≠ v := fun w hw h => by
    rw [mem_neighborFinset, h] at hw; exact hn hw
  have hz : ∀ w ∈ G.neighborFinset u, ∃ z, G.neighborFinset w ∩ G.neighborFinset v = {z} :=
    fun w hw => card_eq_one.1 (hG w v (hwv w hw))
  classical
  let f : V → V := fun w => if h : w ∈ G.neighborFinset u then (hz w h).choose else w
  have hf : ∀ w (h : w ∈ G.neighborFinset u),
      G.neighborFinset w ∩ G.neighborFinset v = {f w} := fun w h => by
    simp only [f, h, ↓reduceDIte]; exact (hz w h).choose_spec
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine card_le_card_of_injOn f (fun w hw => ?_) fun w₁ hw₁ w₂ hw₂ heq => ?_
  · have := (hf w hw).symm ▸ mem_singleton_self (f w)
    exact (mem_inter.1 this).2
  · by_contra hne
    have h1 : f w₁ ∈ G.neighborFinset w₁ ∩ G.neighborFinset v := by
      rw [hf w₁ hw₁]; exact mem_singleton_self _
    have h2 : f w₂ ∈ G.neighborFinset w₂ ∩ G.neighborFinset v := by
      rw [hf w₂ hw₂]; exact mem_singleton_self _
    rw [← heq] at h2
    have hz1 : f w₁ ∈ G.neighborFinset w₁ ∩ G.neighborFinset w₂ :=
      mem_inter.2 ⟨(mem_inter.1 h1).1, (mem_inter.1 h2).1⟩
    have a1 : G.Adj u w₁ := (mem_neighborFinset _ _ _).1 hw₁
    have a2 : G.Adj u w₂ := (mem_neighborFinset _ _ _).1 hw₂
    have hu : u ∈ G.neighborFinset w₁ ∩ G.neighborFinset w₂ := by
      rw [mem_inter, mem_neighborFinset, mem_neighborFinset]
      exact ⟨a1.symm, a2.symm⟩
    have hzu : f w₁ ≠ u := fun h => by
      have := (mem_inter.1 h1).2
      rw [h, mem_neighborFinset] at this
      exact hn this.symm
    have := two_le_of_mem hzu hz1 hu
    rw [hG w₁ w₂ hne] at this
    omega

theorem degree_eq_of_not_adj (hG : IsFriendship G) {u v : V} (hn : ¬ G.Adj u v) :
    G.degree u = G.degree v :=
  le_antisymm (degree_le_of_not_adj hG hn) (degree_le_of_not_adj hG fun h => hn h.symm)

theorem adj_or_adj (hG : IsFriendship G) {u v : V} (hd : G.degree u ≠ G.degree v) (x : V) :
    G.Adj x u ∨ G.Adj x v := by
  by_contra h
  push Not at h
  exact hd ((degree_eq_of_not_adj hG h.1).symm.trans (degree_eq_of_not_adj hG h.2))

theorem adj_of_degree_ne (hG : IsFriendship G) {u v : V} (hd : G.degree u ≠ G.degree v) :
    G.Adj u v := by
  by_contra h
  exact hd (degree_eq_of_not_adj hG h)

/-- The key configuration: `u` is universal. -/
theorem universal_of (hG : IsFriendship G) {u v w : V} (hd : G.degree u ≠ G.degree v)
    (hw : G.neighborFinset u ∩ G.neighborFinset v = {w}) (hdw : G.degree w ≠ G.degree u) :
    ∀ x, x ≠ u → G.Adj u x := by
  have hwmem : w ∈ G.neighborFinset u ∩ G.neighborFinset v := hw ▸ mem_singleton_self w
  have hwu : G.Adj u w := by simpa using (mem_inter.1 hwmem).1
  have hwv : G.Adj v w := by simpa using (mem_inter.1 hwmem).2
  have huv : G.Adj u v := adj_of_degree_ne hG hd
  intro x hxu
  by_cases hxv : x = v
  · rw [hxv]; exact huv
  by_cases hxw : x = w
  · rw [hxw]; exact hwu
  rcases adj_or_adj hG hd x with h | h
  · exact h.symm
  · by_contra hnu
    have hxw' : G.Adj x w := by
      rcases adj_or_adj hG hdw.symm x with h' | h'
      · exact absurd h'.symm hnu
      · exact h'
    have hvw : v ≠ w := fun h => G.irrefl (h ▸ hwv)
    have h1 : u ∈ G.neighborFinset v ∩ G.neighborFinset w := by
      simp only [mem_inter, mem_neighborFinset]; exact ⟨huv.symm, hwu.symm⟩
    have h2 : x ∈ G.neighborFinset v ∩ G.neighborFinset w := by
      simp only [mem_inter, mem_neighborFinset]; exact ⟨h.symm, hxw'.symm⟩
    have := two_le_of_mem (Ne.symm hxu) h1 h2
    rw [hG v w hvw] at this
    omega

/-- **Without a universal vertex, a friendship graph is regular.** -/
theorem degree_eq (hG : IsFriendship G) (hno : ∀ v, ∃ w, w ≠ v ∧ ¬ G.Adj v w) (u v : V) :
    G.degree u = G.degree v := by
  by_contra hd
  have huv : u ≠ v := fun h => hd (h ▸ rfl)
  obtain ⟨w, hw⟩ := card_eq_one.1 (hG u v huv)
  by_cases hdw : G.degree w = G.degree u
  · have hdw' : G.degree w ≠ G.degree v := fun h => hd (hdw.symm.trans h)
    rw [inter_comm] at hw
    obtain ⟨x, hxv, hx⟩ := hno v
    exact hx (universal_of hG (Ne.symm hd) hw hdw' x hxv)
  · obtain ⟨x, hxu, hx⟩ := hno u
    exact hx (universal_of hG hd hw hdw x hxu)

omit [DecidableEq V] in
/-- A vertex of degree `n - 1` is universal. -/
theorem universal_of_degree (v : V) (hv : G.degree v + 1 = Fintype.card V) :
    ∀ w, w ≠ v → G.Adj v w := by
  classical
  have hsub : G.neighborFinset v ⊆ univ.erase v := fun w hw =>
    mem_erase.2 ⟨fun h => by rw [h] at hw; simp at hw, mem_univ _⟩
  have heq := eq_of_subset_of_card_le hsub (by
    rw [card_erase_of_mem (mem_univ _), card_univ, card_neighborFinset_eq_degree]; omega)
  intro w hw
  have : w ∈ G.neighborFinset v := heq ▸ mem_erase.2 ⟨hw, mem_univ _⟩
  simpa using this

/-- **The friendship theorem.** -/
theorem exists_politician [Nonempty V] (hG : IsFriendship G) : ∃ v, ∀ w, w ≠ v → G.Adj v w := by
  by_contra hno
  push Not at hno
  have hno' : ∀ v, ∃ w, w ≠ v ∧ ¬ G.Adj v w := hno
  obtain ⟨v₀⟩ := ‹Nonempty V›
  set k := G.degree v₀
  have hreg : G.IsRegularOfDegree k := fun v => degree_eq hG hno' v v₀
  -- `A² = (k - 1) I + J`
  have hAA : G.adjMatrix ℝ * G.adjMatrix ℝ = ((k : ℝ) - 1) • (1 : Matrix V V ℝ) + J := by
    ext u v
    by_cases huv : u = v
    · subst huv
      rw [adjMatrix_mul_self_apply_self, hreg.degree_eq u]
      simp [J]
    · have hA : (G.adjMatrix ℝ * G.adjMatrix ℝ) u v =
          #(G.neighborFinset u ∩ G.neighborFinset v) := by
        rw [adjMatrix_mul_apply]
        simp only [adjMatrix_apply, sum_boole]
        congr 2
        ext w
        simp [mem_neighborFinset, adj_comm]
      rw [hA, hG u v huv]
      simp [J, Matrix.one_apply_ne huv]
  set A := G.adjMatrix ℝ
  have hAJ : A * J = (k : ℝ) • J := adj_mul_J G hreg
  have hJA : J * A = (k : ℝ) • J := J_mul_adj G hreg
  -- `n = k² - k + 1`
  set n : ℝ := ((Fintype.card V : ℕ) : ℝ) with hn_def
  have hn : n = (k : ℝ) ^ 2 - k + 1 := by
    have h := congrArg (· * (J : Matrix V V ℝ)) hAA
    simp only [Matrix.mul_assoc, hAJ, Matrix.mul_smul, Matrix.add_mul, J_mul_J,
      Matrix.smul_mul, Matrix.one_mul, smul_smul] at h
    have := congrFun (congrFun h v₀) v₀
    simp only [Matrix.smul_apply, Matrix.add_apply, J, of_apply, smul_eq_mul, mul_one] at this
    rw [hn_def]; linarith
  -- small degrees: a single vertex, which is universal
  have hk2 : 2 ≤ k := by
    by_contra hk
    have hcard : Fintype.card V = 1 := by
      have : (Fintype.card V : ℝ) = 1 := by
        rw [← hn_def, hn]
        interval_cases k <;> norm_num
      exact_mod_cast this
    obtain ⟨w, hw, -⟩ := hno' v₀
    exact hw (Fintype.card_le_one_iff.1 hcard.le w v₀)
  have hn0 : n ≠ 0 := by rw [hn]; nlinarith
  set E : Matrix V V ℝ := n⁻¹ • J
  have hJ : (J : Matrix V V ℝ) = n • E := by
    simp only [E, smul_smul, mul_inv_cancel₀ hn0, one_smul]
  have hEE : E * E = E := by
    simp only [E, Matrix.smul_mul, Matrix.mul_smul, J_mul_J, smul_smul, ← hn_def]
    rw [show n⁻¹ * (n⁻¹ * n) = n⁻¹ by field_simp]
  have hAE : A * E = (k : ℝ) • E := by simp only [E, Matrix.mul_smul, hAJ, smul_smul, mul_comm]
  have hEA : E * A = (k : ℝ) • E := by simp only [E, Matrix.smul_mul, hJA, smul_smul, mul_comm]
  have hAA' : A * A = ((k : ℝ) - 1) • (1 : Matrix V V ℝ) + n • E := by rw [hAA, hJ]
  set F : Matrix V V ℝ := 1 - E
  set B : Matrix V V ℝ := A - (k : ℝ) • E
  have hB2 : B * B = ((k : ℝ) - 1) • F := by
    simp only [B, F, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, hAA',
      hAE, hEA, hEE]
    rw [hn]
    module
  have hBF : B * F = B := by
    simp only [B, F, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_one, hAE, hEE]
    module
  have hFB : F * B = B := by
    simp only [B, F, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.one_mul, hEA, hEE]
    module
  have hFF : F * F = F := by
    simp only [F, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, hEE]
    abel
  have htrE : E.trace = 1 := by
    simp only [E, Matrix.trace_smul, trace_J, smul_eq_mul, ← hn_def, inv_mul_cancel₀ hn0]
  have htrB : B.trace = -k := by
    simp only [B, Matrix.trace_sub, Matrix.trace_smul, A, trace_adjMatrix, htrE, smul_eq_mul]
    ring
  set t := Real.sqrt ((k : ℝ) - 1)
  have hk1 : (0 : ℝ) < k - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    linarith
  have ht0 : 0 < t := Real.sqrt_pos.2 hk1
  have ht2 : t ^ 2 = k - 1 := Real.sq_sqrt hk1.le
  set R : Matrix V V ℝ := t⁻¹ • B
  have hRR : R * R = F := by
    simp only [R, Matrix.smul_mul, Matrix.mul_smul, hB2, smul_smul]
    rw [← ht2, show t⁻¹ * (t⁻¹ * t ^ 2) = 1 by field_simp, one_smul]
  have hRF : R * F = R := by simp only [R, Matrix.smul_mul, hBF]
  have hFR : F * R = R := by simp only [R, Matrix.mul_smul, hFB]
  have hP : ((1 / 2 : ℝ) • (F + R)) * ((1 / 2 : ℝ) • (F + R)) = (1 / 2 : ℝ) • (F + R) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_add, Matrix.add_mul, hFF, hRR,
      hRF, hFR]
    module
  have hQ : ((1 / 2 : ℝ) • (F - R)) * ((1 / 2 : ℝ) • (F - R)) = (1 / 2 : ℝ) • (F - R) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_sub, Matrix.sub_mul, hFF, hRR,
      hRF, hFR]
    module
  obtain ⟨r₁, hr₁⟩ := exists_nat_trace_of_idem hP
  obtain ⟨r₂, hr₂⟩ := exists_nat_trace_of_idem hQ
  have htrR : R.trace = r₁ - r₂ := by
    rw [← hr₁, ← hr₂]
    simp only [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sub, smul_eq_mul]
    ring
  have hrel : -(k : ℝ) = t * (r₁ - r₂) := by
    rw [← htrR, ← htrB]
    simp only [R, Matrix.trace_smul, smul_eq_mul]
    field_simp
  have hr : (r₁ : ℝ) - r₂ ≠ 0 := by
    intro h; rw [h, mul_zero] at hrel
    have : (k : ℝ) = 0 := by linarith
    have : k = 0 := by exact_mod_cast this
    omega
  have htq : t = ((-(k : ℚ) / ((r₁ : ℚ) - r₂) : ℚ) : ℝ) := by
    push_cast
    field_simp
    linarith
  have hsq : IsSquare (k - 1) := by
    by_contra hns
    have hirr := irrational_sqrt_natCast_iff.2 hns
    have hcast : (((k - 1 : ℕ)) : ℝ) = k - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast] at hirr
    exact hirr.ne_rat _ htq
  obtain ⟨s, hs⟩ := hsq
  have hts : t = s := by
    have hcast : ((k : ℝ) - 1) = (s : ℝ) ^ 2 := by
      have : ((k - 1 : ℕ) : ℝ) = ((s * s : ℕ) : ℝ) := by rw [hs]
      rw [Nat.cast_sub (by omega)] at this
      push_cast at this; linarith
    simp only [t, hcast, Real.sqrt_sq (Nat.cast_nonneg s)]
  rw [hts] at hrel
  have hint : -(k : ℤ) = s * ((r₁ : ℤ) - r₂) := by
    have : ((-(k : ℤ) : ℤ) : ℝ) = ((s * ((r₁ : ℤ) - r₂) : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hdvd : (s : ℤ) ∣ 1 := by
    refine ⟨-((r₁ : ℤ) - r₂) - s, ?_⟩
    have hk : (k : ℤ) = s * s + 1 := by
      have : k = s * s + 1 := by omega
      exact_mod_cast this
    linear_combination -hint - hk
  have hs1 : s = 1 := by
    have : (s : ℤ) = 1 := by
      rcases Int.isUnit_iff.1 (isUnit_of_dvd_one hdvd) with h | h
      · exact h
      · have : (0 : ℤ) ≤ s := Nat.cast_nonneg s; omega
    exact_mod_cast this
  have hk_eq : k = 2 := by rw [hs1] at hs; omega
  -- a triangle: every vertex is universal
  have hcard : Fintype.card V = 3 := by
    have : (Fintype.card V : ℝ) = 3 := by rw [← hn_def, hn, hk_eq]; norm_num
    exact_mod_cast this
  obtain ⟨w, hw, hnw⟩ := hno' v₀
  exact hnw (universal_of_degree v₀ (by rw [hcard]; omega) w hw)

end Friendship
