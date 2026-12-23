/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.LovaszLocalLemmaApps
import FTQCLean.Classical.Designs

/-!
# Ramsey numbers: the Erdős–Szekeres upper bound and the Erdős and Spencer lower bounds

Colour the pairs of a finite set `V` by `c : Finset V → Bool` (only the values on `2`-sets
matter). A set `T` is `b`-*monochromatic* if every pair inside `T` has colour `b`
(`Ramsey.Mono`).

* **Erdős–Szekeres** (`Ramsey.exists_mono`). For `k, l ≥ 1`, every set `W` with
  `|W| ≥ C(k + l - 2, k - 1)` contains a `true`-monochromatic `k`-set or a
  `false`-monochromatic `l`-set: `R(k, l) ≤ C(k + l - 2, k - 1)`. Pick `v ∈ W` and split the
  rest by the colour of the pair with `v`; Pascal's rule makes one side large enough for
  induction.
* **Erdős's lower bound** (`Ramsey.exists_no_mono`). If `2 C(n, k) < 2^{C(k, 2)}`, some colouring
  of the pairs of an `n`-set has no monochromatic `k`-set: `R(k, k) > n`. A fixed `k`-set is
  monochromatic for a `2^{1 - C(k, 2)}` fraction of colourings; take a union bound.
  In particular `R(k, k) > 2^{k/2}` for `k ≥ 3` (`Ramsey.exists_no_mono_of_sq_le`).
* **Spencer's lower bound** (`Ramsey.exists_no_mono_lll`). The same conclusion holds if
  `e (C(k, 2) C(n - 2, k - 2) + 1) ≤ 2^{C(k, 2) - 1}`, by the Local Lemma: the event for `T`
  depends only on events for `k`-sets sharing a pair with `T`.

## References

* P. Erdős and G. Szekeres, *A combinatorial problem in geometry*, Compos. Math. 2 (1935).
* P. Erdős, *Some remarks on the theory of graphs*, Bull. Amer. Math. Soc. 53 (1947).
* J. Spencer, *Ramsey's theorem—a new lower bound*, J. Combin. Theory Ser. A 18 (1975).
* N. Alon and J. H. Spencer, *The Probabilistic Method*, 4th ed., Wiley (2016), §1.1 and §5.3.
-/

open Finset

namespace Ramsey

variable {V : Type*}

/-- Every pair inside `T` has colour `b`. -/
def Mono (c : Finset V → Bool) (b : Bool) (T : Finset V) : Prop :=
  ∀ e ∈ T.powersetCard 2, c e = b

instance Mono.decidable (c : Finset V → Bool) (b : Bool) (T : Finset V) :
    Decidable (Mono c b T) := by
  unfold Mono
  infer_instance

theorem Mono.mono {c : Finset V → Bool} {b : Bool} {S T : Finset V} (h : Mono c b T)
    (hST : S ⊆ T) : Mono c b S := fun e he =>
  h e (powersetCard_mono hST he)

/-- Adding a vertex joined in colour `b` to all of a `b`-monochromatic set. -/
theorem Mono.insert [DecidableEq V] {c : Finset V → Bool} {b : Bool} {T : Finset V} {v : V}
    (h : Mono c b T) (hv : ∀ u ∈ T, c {u, v} = b) : Mono c b (insert v T) := by
  intro e he
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.1 he
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 hcard
  have hx := hsub (mem_insert_self x {y})
  have hy := hsub (mem_insert_of_mem (mem_singleton_self y))
  rcases mem_insert.1 hx with rfl | hxT <;> rcases mem_insert.1 hy with rfl | hyT
  · exact absurd rfl hxy
  · rw [pair_comm]
    exact hv y hyT
  · exact hv x hxT
  · exact h _ (mem_powersetCard.2 ⟨by simp [insert_subset_iff, hxT, hyT], card_pair hxy⟩)

theorem mono_of_card_le_one {c : Finset V → Bool} {b : Bool} {T : Finset V} (hT : #T ≤ 1) :
    Mono c b T := by
  intro e he
  have := card_le_card (mem_powersetCard.1 he).1
  rw [(mem_powersetCard.1 he).2] at this
  omega

/-- **The Erdős–Szekeres bound** `R(k, l) ≤ C(k + l - 2, k - 1)`. -/
theorem exists_mono (c : Finset V → Bool) :
    ∀ (m k l : ℕ), k + l = m → 1 ≤ k → 1 ≤ l → ∀ W : Finset V,
      (k + l - 2).choose (k - 1) ≤ #W →
      (∃ T ⊆ W, #T = k ∧ Mono c true T) ∨ ∃ T ⊆ W, #T = l ∧ Mono c false T := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro k l hm hk hl W hW
  -- base cases
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · have hk1 : k = 1 := by omega
    subst hk1
    have : 0 < #W := lt_of_lt_of_le (Nat.choose_pos (by omega)) hW
    obtain ⟨v, hv⟩ := card_pos.1 this
    exact Or.inl ⟨{v}, singleton_subset_iff.2 hv, card_singleton v,
      mono_of_card_le_one (by simp)⟩
  rcases Nat.lt_or_ge l 2 with hl2 | hl2
  · have hl1 : l = 1 := by omega
    subst hl1
    have : 0 < #W := lt_of_lt_of_le (Nat.choose_pos (by omega)) hW
    obtain ⟨v, hv⟩ := card_pos.1 this
    exact Or.inr ⟨{v}, singleton_subset_iff.2 hv, card_singleton v,
      mono_of_card_le_one (by simp)⟩
  -- split at a vertex
  have hpos : 0 < #W := lt_of_lt_of_le (Nat.choose_pos (by omega)) hW
  obtain ⟨v, hv⟩ := card_pos.1 hpos
  set R := W.erase v
  set Nt := R.filter fun u => c {u, v} = true
  set Nf := R.filter fun u => ¬ c {u, v} = true
  have hsplit : #Nt + #Nf = #W - 1 := by
    rw [card_filter_add_card_filter_not, card_erase_of_mem hv]
  have hpascal : (k + l - 2).choose (k - 1) =
      (k - 1 + l - 2).choose (k - 1 - 1) + (k + (l - 1) - 2).choose (k - 1) := by
    have h1 : k + l - 2 = (k + l - 3) + 1 := by omega
    have h2 : k - 1 = (k - 2) + 1 := by omega
    rw [h1, h2, Nat.choose_succ_succ]
    congr 2 <;> omega
  rcases Nat.lt_or_ge (#Nt) ((k - 1 + l - 2).choose (k - 1 - 1)) with hNt | hNt
  · -- `Nf` is large: induct on `(k, l - 1)`
    have hNf : (k + (l - 1) - 2).choose (k - 1) ≤ #Nf := by omega
    rcases ih (k + (l - 1)) (by omega) k (l - 1) rfl hk (by omega) Nf hNf with
      ⟨T, hT, hTk, hTm⟩ | ⟨T, hT, hTl, hTm⟩
    · exact Or.inl ⟨T, hT.trans ((filter_subset _ _).trans (erase_subset _ _)), hTk, hTm⟩
    · refine Or.inr ⟨insert v T, insert_subset hv (hT.trans ((filter_subset _ _).trans
        (erase_subset _ _))), ?_, hTm.insert fun u hu => ?_⟩
      · have : v ∉ T := fun h => by
          have := hT h
          simp [Nf, R] at this
        rw [card_insert_of_notMem this, hTl]
        omega
      · have := (mem_filter.1 (hT hu)).2
        simpa using this
  · -- `Nt` is large: induct on `(k - 1, l)`
    rcases ih (k - 1 + l) (by omega) (k - 1) l rfl (by omega) hl Nt hNt with
      ⟨T, hT, hTk, hTm⟩ | ⟨T, hT, hTl, hTm⟩
    · refine Or.inl ⟨insert v T, insert_subset hv (hT.trans ((filter_subset _ _).trans
        (erase_subset _ _))), ?_, hTm.insert fun u hu => (mem_filter.1 (hT hu)).2⟩
      have : v ∉ T := fun h => by
        have := hT h
        simp [Nt, R] at this
      rw [card_insert_of_notMem this, hTk]
      omega
    · exact Or.inr ⟨T, hT.trans ((filter_subset _ _).trans (erase_subset _ _)), hTl, hTm⟩

variable [Fintype V]

/-- The number of colourings for which a given `k`-set is `b`-monochromatic. -/
theorem card_mono [DecidableEq V] {T : Finset V} {k : ℕ} (hT : #T = k) (b : Bool) :
    #(univ.filter fun c : Finset V → Bool => Mono c b T) * 2 ^ k.choose 2 =
      Fintype.card (Finset V → Bool) := by
  have h := LLL.card_filter_eq_on (T.powersetCard 2) (fun _ => b)
  rw [card_powersetCard, hT] at h
  rw [← h]
  congr 2
  ext c
  simp [Mono]

/-- **Erdős's lower bound:** if `2 C(n, k) < 2^{C(k, 2)}`, some colouring of the pairs has no
monochromatic `k`-set. -/
theorem exists_no_mono {k : ℕ} (h : 2 * (Fintype.card V).choose k < 2 ^ k.choose 2) :
    ∃ c : Finset V → Bool, ∀ T : Finset V, #T = k → ¬ Mono c true T ∧ ¬ Mono c false T := by
  classical
  set N := Fintype.card (Finset V → Bool)
  set bad := ((univ : Finset V).powersetCard k).biUnion fun T =>
    univ.filter fun c : Finset V → Bool => Mono c true T ∨ Mono c false T
  have hbad : #bad * 2 ^ k.choose 2 ≤ 2 * (Fintype.card V).choose k * N := by
    have h1 := card_biUnion_le (s := (univ : Finset V).powersetCard k)
      (t := fun T => univ.filter fun c : Finset V → Bool => Mono c true T ∨ Mono c false T)
    have h2 : ∀ T ∈ (univ : Finset V).powersetCard k,
        #(univ.filter fun c : Finset V → Bool => Mono c true T ∨ Mono c false T) *
          2 ^ k.choose 2 ≤ 2 * N := by
      intro T hT
      have hTk := (mem_powersetCard.1 hT).2
      rw [filter_or]
      calc _ ≤ (#(univ.filter fun c : Finset V → Bool => Mono c true T) +
              #(univ.filter fun c : Finset V → Bool => Mono c false T)) * 2 ^ k.choose 2 :=
            Nat.mul_le_mul_right _ (card_union_le _ _)
        _ = 2 * N := by rw [add_mul, card_mono hTk, card_mono hTk]; ring
    calc #bad * 2 ^ k.choose 2
        ≤ (∑ T ∈ (univ : Finset V).powersetCard k,
            #(univ.filter fun c : Finset V → Bool => Mono c true T ∨ Mono c false T)) *
            2 ^ k.choose 2 := Nat.mul_le_mul_right _ h1
      _ = ∑ T ∈ (univ : Finset V).powersetCard k,
            #(univ.filter fun c : Finset V → Bool => Mono c true T ∨ Mono c false T) *
            2 ^ k.choose 2 := sum_mul _ _ _
      _ ≤ ∑ _T ∈ (univ : Finset V).powersetCard k, 2 * N := sum_le_sum h2
      _ = 2 * (Fintype.card V).choose k * N := by
          rw [sum_const, card_powersetCard, card_univ, smul_eq_mul]; ring
  have hlt : #bad < N := by
    have hN : 0 < N := Fintype.card_pos
    by_contra hge
    push Not at hge
    have : N * 2 ^ k.choose 2 ≤ 2 * (Fintype.card V).choose k * N :=
      (Nat.mul_le_mul_right _ hge).trans hbad
    have h' : N * 2 ^ k.choose 2 ≤ N * (2 * (Fintype.card V).choose k) := by
      rw [mul_comm N]; linarith
    have := Nat.le_of_mul_le_mul_left h' hN
    omega
  obtain ⟨c, -, hc⟩ := exists_mem_notMem_of_card_lt_card
    (s := bad) (t := univ) (by rw [card_univ]; exact hlt)
  refine ⟨c, fun T hT => ?_⟩
  have : c ∉ univ.filter fun c : Finset V → Bool => Mono c true T ∨ Mono c false T := by
    intro hmem
    exact hc (mem_biUnion.2 ⟨T, mem_powersetCard.2 ⟨subset_univ T, hT⟩, hmem⟩)
  simp only [mem_filter, mem_univ, true_and, not_or] at this
  exact this

/-- **Spencer's lower bound via the Local Lemma:** if `k ≥ 2` and
`e (C(k, 2) C(n - 2, k - 2) + 1) ≤ 2^{C(k, 2) - 1}`, some colouring of the pairs has no
monochromatic `k`-set. -/
theorem exists_no_mono_lll {k : ℕ} (hk : 2 ≤ k)
    (h : Real.exp 1 * ((k.choose 2 * (Fintype.card V - 2).choose (k - 2) : ℕ) + 1) ≤
      2 ^ (k.choose 2 - 1)) :
    ∃ c : Finset V → Bool, ∀ T : Finset V, #T = k → ¬ Mono c true T ∧ ¬ Mono c false T := by
  classical
  set ι := {T : Finset V // #T = k}
  have hk2 : 1 ≤ k.choose 2 := Nat.choose_pos hk
  -- the neighbours of `i` are `k`-sets sharing a pair with `i`
  have hd : ∀ i : ι, #(univ.filter fun j : ι => j ≠ i ∧
      ¬ Disjoint (i.val.powersetCard 2) (j.val.powersetCard 2)) ≤
      k.choose 2 * (Fintype.card V - 2).choose (k - 2) := by
    intro i
    set t := (i.val.powersetCard 2).biUnion fun P =>
      (univ : Finset V).powerset.filter fun T => P ⊆ T ∧ #T = k
    have hmaps : Set.MapsTo Subtype.val
        (↑(univ.filter fun j : ι =>
          j ≠ i ∧ ¬ Disjoint (i.val.powersetCard 2) (j.val.powersetCard 2) :
          Finset ι) : Set ι) (↑t : Set (Finset V)) := by
      intro j hj
      simp only [coe_filter, mem_univ, true_and] at hj
      obtain ⟨P, hPi, hPj⟩ := not_disjoint_iff.1 hj.2
      simp only [mem_coe, t, mem_biUnion, mem_filter, mem_powerset, subset_univ, true_and]
      exact ⟨P, hPi, (mem_powersetCard.1 hPj).1, j.property⟩
    refine (card_le_card_of_injOn Subtype.val hmaps Subtype.val_injective.injOn).trans ?_
    refine (card_biUnion_le).trans ?_
    calc ∑ P ∈ i.val.powersetCard 2, #((univ : Finset V).powerset.filter fun T => P ⊆ T ∧ #T = k)
        = ∑ _P ∈ i.val.powersetCard 2, (Fintype.card V - 2).choose (k - 2) := by
          refine sum_congr rfl fun P hP => ?_
          have hP2 := (mem_powersetCard.1 hP).2
          rw [Designs.card_between (subset_univ P) (by omega), card_univ, hP2]
      _ = k.choose 2 * (Fintype.card V - 2).choose (k - 2) := by
          rw [sum_const, card_powersetCard, i.property, smul_eq_mul]
    exact le_rfl
  obtain ⟨c, hc⟩ := LLL.exists_two_coloring (V := Finset V) (ι := ι)
    (fun T => T.val.powersetCard 2) (k := k.choose 2)
    (d := k.choose 2 * (Fintype.card V - 2).choose (k - 2)) hk2
    (fun T => by rw [card_powersetCard, T.property]) hd h
  refine ⟨c, fun T hT => ?_⟩
  obtain ⟨⟨u, hu, hu'⟩, ⟨w, hw, hw'⟩⟩ := hc ⟨T, hT⟩
  exact ⟨fun hm => Bool.false_ne_true (hw'.symm.trans (hm w hw)),
    fun hm => Bool.false_ne_true ((hm u hu).symm.trans hu')⟩

omit [Fintype V] in
theorem four_mul_two_pow_lt_factorial_sq {k : ℕ} (hk : 3 ≤ k) : 4 * 2 ^ k < (k.factorial) ^ 2 := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.factorial_succ, mul_pow, pow_succ]
    have h1 : 2 ≤ (k + 1) ^ 2 := by nlinarith
    calc 4 * (2 ^ k * 2) = 2 * (4 * 2 ^ k) := by ring
      _ < 2 * k.factorial ^ 2 := by omega
      _ ≤ (k + 1) ^ 2 * k.factorial ^ 2 := Nat.mul_le_mul_right _ h1

/-- **`R(k, k) > 2^{k/2}`** (Erdős): for `k ≥ 3`, if `n² ≤ 2^k` some colouring of the pairs of an
`n`-set has no monochromatic `k`-set. -/
theorem exists_no_mono_of_sq_le {k : ℕ} (hk : 3 ≤ k) (hn : Fintype.card V ^ 2 ≤ 2 ^ k) :
    ∃ c : Finset V → Bool, ∀ T : Finset V, #T = k → ¬ Mono c true T ∧ ¬ Mono c false T := by
  refine exists_no_mono ?_
  set n := Fintype.card V
  set C := n.choose k
  -- `k! C ≤ n^k`
  have h1 : k.factorial * C ≤ n ^ k := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow n k
  have h2 : (n ^ k) ^ 2 ≤ 2 ^ (k * k) := by
    rw [← pow_mul, mul_comm k 2, pow_mul, pow_mul]
    exact Nat.pow_le_pow_left hn k
  have hck : k.choose 2 * 2 = k * (k - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.div_mul_cancel (Nat.even_mul_pred_self k).two_dvd
  have hkk : k * k = k * (k - 1) + k := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  have h3 := four_mul_two_pow_lt_factorial_sq hk
  -- `(2 C)² (k!)² ≤ 4 · 2^{k²} < (k!)² 2^{k(k-1)}`
  have hP : 0 < 2 ^ (k * (k - 1)) := by positivity
  have key : (2 * C) ^ 2 * k.factorial ^ 2 < 2 ^ (k * (k - 1)) * k.factorial ^ 2 := by
    calc (2 * C) ^ 2 * k.factorial ^ 2 = 4 * (k.factorial * C) ^ 2 := by ring
      _ ≤ 4 * (n ^ k) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 2)
      _ ≤ 4 * 2 ^ (k * k) := Nat.mul_le_mul_left _ h2
      _ = 2 ^ (k * (k - 1)) * (4 * 2 ^ k) := by rw [hkk, pow_add]; ring
      _ < 2 ^ (k * (k - 1)) * k.factorial ^ 2 := Nat.mul_lt_mul_of_pos_left h3 hP
  have key' : (2 * C) ^ 2 < (2 ^ k.choose 2) ^ 2 := by
    rw [← pow_mul, hck]
    exact Nat.lt_of_mul_lt_mul_right key
  exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) key'

end Ramsey
