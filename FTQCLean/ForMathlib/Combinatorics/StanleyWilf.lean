/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.MarcusTardos
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The Stanley–Wilf conjecture

**Theorem** (`StanleyWilf.card_avoiding_le`, Marcus–Tardos 2004). For every permutation `π` of
`Fin k` there is a constant `C` such that at most `C^n` permutations of `Fin n` avoid `π`.

**Proof** (Klazar's reduction to Füredi–Hajnal). Let `T(n)` be the number of `n × n` 0-1 matrices
avoiding `π`. Contracting `2 × 2` blocks maps an avoiding `2N × 2N` matrix to an avoiding
`N × N` matrix `B` (`MarcusTardos.contains_of_contract`), and a matrix is determined by `B`
together with the pattern of each nonempty block, so at most `16^{|B|}` matrices contract to
`B`. Since `|B| ≤ c N` by the Marcus–Tardos theorem, `T(2N) ≤ 16^{cN} T(N)`
(`StanleyWilf.card_avoiders_double`), hence `T(2^j) ≤ 2 · 16^{c 2^j}`. Permutation matrices
are 0-1 matrices, and `T` is monotone, so the number of avoiding permutations of `Fin n` is at
most `2 · 16^{2cn}`.

## References

* A. Marcus and G. Tardos, *Excluded permutation matrices and the Stanley–Wilf conjecture*,
  J. Combin. Theory Ser. A 107 (2004).
* M. Klazar, *The Füredi–Hajnal conjecture implies the Stanley–Wilf conjecture*, Formal Power
  Series and Algebraic Combinatorics (2000).
-/

open Finset MarcusTardos

namespace StanleyWilf

variable {k : ℕ} (π : Equiv.Perm (Fin k))

/-- The `n × n` 0-1 matrices avoiding `π`. -/
noncomputable def avoiders (n : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  haveI := Classical.decPred fun M : Finset (ℕ × ℕ) => ¬Contains π M
  (range n ×ˢ range n).powerset.filter fun M => ¬Contains π M

theorem mem_avoiders {n : ℕ} {M : Finset (ℕ × ℕ)} :
    M ∈ avoiders π n ↔ (∀ p ∈ M, p.1 < n ∧ p.2 < n) ∧ ¬Contains π M := by
  classical
  simp only [avoiders, mem_filter, mem_powerset]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun p hp => ?_, h2⟩
    have := h1 hp
    simp only [mem_product, mem_range] at this
    exact this
  · rintro ⟨h1, h2⟩
    exact ⟨fun p hp => by simpa using h1 p hp, h2⟩

theorem avoiders_mono {n m : ℕ} (h : n ≤ m) : avoiders π n ⊆ avoiders π m := by
  intro M hM
  rw [mem_avoiders] at hM ⊢
  exact ⟨fun p hp => ⟨(hM.1 p hp).1.trans_le h, (hM.1 p hp).2.trans_le h⟩, hM.2⟩

/-- The pattern of the ones of `A` in block `b`. -/
noncomputable def loc (A : Finset (ℕ × ℕ)) (b : ℕ × ℕ) : Finset (Fin 2 × Fin 2) :=
  haveI := Classical.decPred fun ij : Fin 2 × Fin 2 =>
    ∃ p ∈ A, blk 2 p = b ∧ p.1 % 2 = ij.1 ∧ p.2 % 2 = ij.2
  univ.filter fun ij => ∃ p ∈ A, blk 2 p = b ∧ p.1 % 2 = ij.1 ∧ p.2 % 2 = ij.2

theorem eq_of_blk_mod {p q : ℕ × ℕ} (hb : blk 2 p = blk 2 q) (h1 : p.1 % 2 = q.1 % 2)
    (h2 : p.2 % 2 = q.2 % 2) : p = q := by
  have hb1 : p.1 / 2 = q.1 / 2 := congrArg Prod.fst hb
  have hb2 : p.2 / 2 = q.2 / 2 := congrArg Prod.snd hb
  refine Prod.ext ?_ ?_
  · rw [← Nat.div_add_mod p.1 2, ← Nat.div_add_mod q.1 2, hb1, h1]
  · rw [← Nat.div_add_mod p.2 2, ← Nat.div_add_mod q.2 2, hb2, h2]

/-- At most `16^{|B|}` matrices contract to `B`. -/
theorem card_fiber_le (S : Finset (Finset (ℕ × ℕ))) (B : Finset (ℕ × ℕ)) :
    #(S.filter fun A => contract 2 A = B) ≤ 16 ^ #B := by
  classical
  have hcard : Fintype.card (B → Finset (Fin 2 × Fin 2)) = 16 ^ #B := by
    rw [Fintype.card_fun, Fintype.card_finset, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_coe]
    norm_num
  rw [← hcard, ← card_univ]
  refine card_le_card_of_injOn (fun A b => loc A b) (fun _ _ => mem_coe.2 (mem_univ _)) ?_
  have hsub : ∀ A A', contract 2 A = B → contract 2 A' = B →
      (fun b : B => loc A b) = (fun b : B => loc A' b) → A ⊆ A' := by
    intro A A' hA hA' hloc p hp
    have hbB : blk 2 p ∈ B := hA ▸ mem_image_of_mem _ hp
    have hmem : ((⟨p.1 % 2, Nat.mod_lt _ two_pos⟩ : Fin 2), (⟨p.2 % 2, Nat.mod_lt _ two_pos⟩ :
        Fin 2)) ∈ loc A (blk 2 p) := by
      simp only [loc, mem_filter, mem_univ, true_and]
      exact ⟨p, hp, rfl, rfl, rfl⟩
    have := congrFun hloc ⟨blk 2 p, hbB⟩
    simp only at this
    rw [this] at hmem
    simp only [loc, mem_filter, mem_univ, true_and] at hmem
    obtain ⟨q, hq, hqb, hq1, hq2⟩ := hmem
    rw [← eq_of_blk_mod hqb hq1 hq2]
    exact hq
  intro A hA A' hA' h
  have hA1 := (mem_filter.1 (mem_coe.1 hA)).2
  have hA1' := (mem_filter.1 (mem_coe.1 hA')).2
  exact Subset.antisymm (hsub A A' hA1 hA1' h) (hsub A' A hA1' hA1 h.symm)

/-- The Marcus–Tardos constant `c` with `|M| ≤ c n`. -/
def mt (k : ℕ) : ℕ := cst k * k ^ 2

theorem contract_mem_avoiders {N : ℕ} {A : Finset (ℕ × ℕ)} (hA : A ∈ avoiders π (2 * N)) :
    contract 2 A ∈ avoiders π N := by
  rw [mem_avoiders] at hA ⊢
  refine ⟨fun b hb => ?_, fun h => hA.2 (contains_of_contract h)⟩
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hb
  have := hA.1 p hp
  exact ⟨(Nat.div_lt_iff_lt_mul two_pos).2 (by linarith [this.1]),
    (Nat.div_lt_iff_lt_mul two_pos).2 (by linarith [this.2])⟩

/-- **Klazar's recurrence**: `T(2N) ≤ 16^{cN} T(N)`. -/
theorem card_avoiders_double (N : ℕ) :
    #(avoiders π (2 * N)) ≤ #(avoiders π N) * 16 ^ (mt k * N) := by
  classical
  rw [card_eq_sum_card_fiberwise (f := contract 2) (t := avoiders π N)
    fun A hA => contract_mem_avoiders π hA]
  calc ∑ B ∈ avoiders π N, #((avoiders π (2 * N)).filter fun A => contract 2 A = B)
      ≤ ∑ B ∈ avoiders π N, 16 ^ #B := sum_le_sum fun B _ => card_fiber_le _ B
    _ ≤ ∑ _B ∈ avoiders π N, 16 ^ (mt k * N) := sum_le_sum fun B hB => by
        rw [mem_avoiders] at hB
        exact Nat.pow_le_pow_right (by norm_num) (card_le π N B hB.1 hB.2)
    _ = #(avoiders π N) * 16 ^ (mt k * N) := by rw [sum_const, smul_eq_mul]

theorem card_avoiders_pow (j : ℕ) : #(avoiders π (2 ^ j)) ≤ 2 * 16 ^ (mt k * 2 ^ j) := by
  induction j with
  | zero =>
    have hsub : avoiders π (2 ^ 0) ⊆ ({(0, 0)} : Finset (ℕ × ℕ)).powerset := by
      intro M hM
      rw [mem_avoiders] at hM
      refine mem_powerset.2 fun p hp => ?_
      have := hM.1 p hp
      simp only [pow_zero, Nat.lt_one_iff] at this
      simp [Prod.ext_iff, this.1, this.2]
    calc #(avoiders π (2 ^ 0)) ≤ 2 := (card_le_card hsub).trans (by simp)
      _ ≤ 2 * 16 ^ (mt k * 2 ^ 0) := by
          have : 1 ≤ 16 ^ (mt k * 2 ^ 0) := Nat.one_le_pow _ _ (by norm_num)
          omega
  | succ j ih =>
    calc #(avoiders π (2 ^ (j + 1))) = #(avoiders π (2 * 2 ^ j)) := by rw [pow_succ']
      _ ≤ #(avoiders π (2 ^ j)) * 16 ^ (mt k * 2 ^ j) := card_avoiders_double π _
      _ ≤ 2 * 16 ^ (mt k * 2 ^ j) * 16 ^ (mt k * 2 ^ j) := Nat.mul_le_mul_right _ ih
      _ = 2 * 16 ^ (mt k * 2 ^ (j + 1)) := by rw [mul_assoc, ← pow_add]; ring_nf

/-- The permutation matrix of `σ`. -/
def graph {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (ℕ × ℕ) :=
  univ.image fun i : Fin n => ((i : ℕ), (σ i : ℕ))

theorem graph_injective (n : ℕ) : Function.Injective (graph (n := n)) := by
  intro σ τ h
  ext i
  have hmem : ((i : ℕ), (σ i : ℕ)) ∈ graph τ := h ▸ mem_image_of_mem _ (mem_univ i)
  obtain ⟨j, -, hj⟩ := mem_image.1 hmem
  simp only [Prod.mk.injEq] at hj
  have hij : j = i := Fin.ext hj.1
  rw [hij] at hj
  exact hj.2.symm

/-- **The Stanley–Wilf conjecture** (Marcus–Tardos): at most `C^n` permutations of `Fin n` avoid
`π`, with `C = 2 · 16^{2c}`. -/
theorem card_avoiding_le (n : ℕ) :
    Nat.card {σ : Equiv.Perm (Fin n) // ¬Contains π (graph σ)} ≤ (2 * 16 ^ (2 * mt k)) ^ n := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [pow_zero, Nat.card_eq_fintype_card]
    refine (Fintype.card_subtype_le _).trans ?_
    simp
  have hex : ∃ j, n ≤ 2 ^ j := ⟨n, (Nat.lt_two_pow_self).le⟩
  set j := Nat.find hex
  have hj : n ≤ 2 ^ j := Nat.find_spec hex
  have hjle : 2 ^ j ≤ 2 * n := by
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · rw [h0, pow_zero]
      omega
    · have hlt : ¬n ≤ 2 ^ (j - 1) := Nat.find_min hex (by omega)
      push Not at hlt
      calc 2 ^ j = 2 * 2 ^ (j - 1) := by rw [← pow_succ']; congr 1; omega
        _ ≤ 2 * n := Nat.mul_le_mul_left _ hlt.le
  have hinj : Nat.card {σ : Equiv.Perm (Fin n) // ¬Contains π (graph σ)} ≤
      #(avoiders π n) := by
    rw [Nat.card_eq_fintype_card, ← card_univ]
    refine card_le_card_of_injOn (fun σ => graph σ.val) (fun σ _ => ?_)
      fun σ _ τ _ h => Subtype.ext (graph_injective n h)
    rw [mem_coe, mem_avoiders]
    refine ⟨fun p hp => ?_, σ.property⟩
    obtain ⟨i, -, rfl⟩ := mem_image.1 hp
    exact ⟨i.isLt, (σ.val i).isLt⟩
  calc Nat.card {σ : Equiv.Perm (Fin n) // ¬Contains π (graph σ)}
      ≤ #(avoiders π n) := hinj
    _ ≤ #(avoiders π (2 ^ j)) := card_le_card (avoiders_mono π hj)
    _ ≤ 2 * 16 ^ (mt k * 2 ^ j) := card_avoiders_pow π j
    _ ≤ 2 * 16 ^ (mt k * (2 * n)) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hjle))
    _ = 2 * (16 ^ (2 * mt k)) ^ n := by rw [← pow_mul]; ring_nf
    _ ≤ 2 ^ n * (16 ^ (2 * mt k)) ^ n :=
        Nat.mul_le_mul_right _ (by
          calc 2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ n := Nat.pow_le_pow_right two_pos hn)
    _ = (2 * 16 ^ (2 * mt k)) ^ n := (mul_pow _ _ _).symm

end StanleyWilf
