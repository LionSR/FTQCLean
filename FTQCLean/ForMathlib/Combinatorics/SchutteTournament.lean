/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Tournament
import Mathlib.Tactic.NormNum

/-!
# Tournaments with the Schütte property `S_k`

A tournament has property `S_k` if every set of `k` players is beaten by some single other
player. Schütte asked whether such tournaments exist for every `k`; Erdős answered with one of
the first applications of the probabilistic method.

**Theorem** (`Tournament.exists_schutte`, Erdős 1963). If
`C(n, k) · (2^k - 1)^(n-k) < 2^(k(n-k))`, some tournament on `n` players has property `S_k`.
(Equivalently `C(n, k) (1 - 2^{-k})^{n-k} < 1`; this holds for `n ≥ c k² 2^k`.)

**Proof.** For a fixed `k`-set `S`, the event "no `v ∉ S` beats all of `S`" involves the
`(n - k) k` distinct pairs between `S` and its complement, and splits into `n - k` independent
blocks of `k` pairs each. In each block exactly one of the `2^k` orientations is forbidden, so
the event holds in exactly `(2^k - 1)^(n-k) · 2^(N - (n-k)k)` of the `2^N` tournaments
(`card_not_dominated`, from the general block-counting identity `card_avoid`). A union bound over
the `C(n, k)` sets finishes the proof.

* `card_avoid`: for an injective `p : ι × κ → α` and targets `b`, exactly
  `(2^|κ| - 1)^|ι| · 2^(|α| - |ι||κ|)` maps `α → Bool` miss `b` somewhere in every block `i`;
* `exists_schutte`, plus the instance `n = 21, k = 2`.

## References

* P. Erdős, *On a problem in graph theory*, Math. Gaz. 47 (1963).
* N. Alon and J. Spencer, *The Probabilistic Method*, §1.2.
-/

open Finset

namespace Tournament

/-- All but one map `κ → Bool`. -/
theorem card_ne {κ : Type*} [Fintype κ] [DecidableEq κ] (b : κ → Bool) :
    Fintype.card {g : κ → Bool // g ≠ b} = 2 ^ Fintype.card κ - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_eq]

/-- **Block counting**: the maps `α → Bool` that, in every block `i`, differ from the target `b`
at some coordinate `p (i, j)`. -/
theorem card_avoid {α ι κ : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [Fintype κ]
    (p : ι × κ → α) (hp : Function.Injective p) (b : ι × κ → Bool) :
    Fintype.card {T : α → Bool // ∀ i, ∃ j, T (p (i, j)) ≠ b (i, j)} =
      (2 ^ Fintype.card κ - 1) ^ Fintype.card ι *
        2 ^ (Fintype.card α - Fintype.card ι * Fintype.card κ) := by
  classical
  set R := {a : α // a ∉ Set.range p}
  let E : (ι × κ) ⊕ R ≃ α :=
    ((Equiv.ofInjective p hp).sumCongr (Equiv.refl R)).trans
      (Equiv.sumCompl (fun a => a ∈ Set.range p))
  have hE : ∀ x, E.symm (p x) = Sum.inl x := by
    intro x; rw [Equiv.symm_apply_eq]; rfl
  have hcardR : Fintype.card R = Fintype.card α - Fintype.card ι * Fintype.card κ := by
    have := Fintype.card_congr E
    rw [Fintype.card_sum, Fintype.card_prod] at this
    omega
  let Φ : ((ι × κ) → Bool) × (R → Bool) ≃ (α → Bool) :=
    (Equiv.sumArrowEquivProdArrow _ _ Bool).symm.trans (E.arrowCongr (Equiv.refl Bool))
  have hΦ : ∀ y x, Φ y (p x) = y.1 x := by
    intro y x
    change Sum.elim y.1 y.2 (E.symm (p x)) = y.1 x
    rw [hE]; rfl
  let Q : ((ι × κ) → Bool) → Prop := fun f => ∀ i, ∃ j, f (i, j) ≠ b (i, j)
  have e2 : {y : ((ι × κ) → Bool) × (R → Bool) // Q y.1} ≃
      {T : α → Bool // ∀ i, ∃ j, T (p (i, j)) ≠ b (i, j)} :=
    Φ.subtypeEquiv (fun y => by simp only [Q, hΦ])
  have e3 : {y : ((ι × κ) → Bool) × (R → Bool) // Q y.1} ≃ {f // Q f} × (R → Bool) :=
    { toFun := fun y => (⟨y.val.1, y.property⟩, y.val.2)
      invFun := fun z => ⟨(z.1.val, z.2), z.1.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have e4 : {f // Q f} ≃ ((i : ι) → {g : κ → Bool // g ≠ fun j => b (i, j)}) :=
    { toFun := fun f i => ⟨fun j => f.val (i, j), fun h => by
        obtain ⟨j, hj⟩ := f.property i
        exact hj (congrFun h j)⟩
      invFun := fun F => ⟨fun x => (F x.1).val x.2, fun i => by
        by_contra h
        push Not at h
        exact (F i).property (funext h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_congr e2, Fintype.card_congr e3, Fintype.card_prod, Fintype.card_congr e4,
    Fintype.card_pi, Fintype.card_fun, Fintype.card_bool, hcardR]
  congr 1
  simp only [card_ne, Finset.prod_const, Finset.card_univ]

variable {n : ℕ}

theorem ne_of_mem_notMem {S : Finset (Fin n)} {v s : Fin n} (hv : v ∉ S) (hs : s ∈ S) :
    v ≠ s := fun h => hv (h ▸ hs)

/-- `S` is dominated in `T`: some player outside `S` beats every member of `S`. -/
def Dominated (T : Tour n) (S : Finset (Fin n)) : Prop :=
  ∃ v, ∃ hv : v ∉ S, ∀ s, ∀ hs : s ∈ S, Beats T v s (ne_of_mem_notMem hv hs)

instance (T : Tour n) (S : Finset (Fin n)) : Decidable (Dominated T S) := by
  unfold Dominated Beats; infer_instance

/-- The pairs between `S` and its complement. -/
def crossPair (S : Finset (Fin n)) (x : {v // v ∉ S} × {s // s ∈ S}) : Pair n :=
  pair x.1.val x.2.val (ne_of_mem_notMem x.1.property x.2.property)

theorem crossPair_injective (S : Finset (Fin n)) : Function.Injective (crossPair S) := by
  rintro ⟨⟨v, hv⟩, ⟨s, hs⟩⟩ ⟨⟨v', hv'⟩, ⟨s', hs'⟩⟩ h
  rcases (pair_eq_iff _ _).1 h with ⟨h1, h2⟩ | ⟨h1, _⟩
  · simp only at h1 h2; subst h1; subst h2; rfl
  · simp only at h1; subst h1; exact absurd hs' hv

theorem card_not_dominated (S : Finset (Fin n)) :
    #{T : Tour n | ¬ Dominated T S} =
      (2 ^ #S - 1) ^ (n - #S) * 2 ^ (Fintype.card (Pair n) - (n - #S) * #S) := by
  classical
  have hκ : Fintype.card {s // s ∈ S} = #S := Fintype.card_coe S
  have hι : Fintype.card {v // v ∉ S} = n - #S := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
  rw [← hι, ← hκ, ← card_avoid (crossPair S) (crossPair_injective S)
    (fun x => decide (x.1.val < x.2.val)), ← Fintype.card_subtype]
  apply Fintype.card_congr
  apply Equiv.subtypeEquivRight
  intro T
  simp only [Dominated, Beats, crossPair, not_exists, not_forall, Subtype.forall,
    Subtype.exists, ne_eq]

theorem cross_le (S : Finset (Fin n)) : (n - #S) * #S ≤ Fintype.card (Pair n) := by
  have := Fintype.card_le_of_injective _ (crossPair_injective S)
  rwa [Fintype.card_prod, Fintype.card_coe, Fintype.card_subtype_compl, Fintype.card_coe,
    Fintype.card_fin] at this

/-- **Erdős's theorem on the Schütte property `S_k`**: if
`C(n, k) · (2^k - 1)^(n-k) < 2^(k(n-k))`, some tournament on `n` players has property `S_k`:
every set of `k` players is beaten by a single other player. -/
theorem exists_schutte {k : ℕ} (h : n.choose k * (2 ^ k - 1) ^ (n - k) < 2 ^ ((n - k) * k)) :
    ∃ T : Tour n, ∀ S : Finset (Fin n), #S = k → Dominated T S := by
  classical
  by_contra hcon
  push Not at hcon
  set N := Fintype.card (Pair n)
  have hsub : (univ : Finset (Tour n)) ⊆
      (powersetCard k (univ : Finset (Fin n))).biUnion
        (fun S => {T : Tour n | ¬ Dominated T S}) := by
    intro T _
    obtain ⟨S, hS, hd⟩ := hcon T
    simp only [mem_biUnion, mem_powersetCard, mem_filter, mem_univ, true_and]
    exact ⟨S, ⟨subset_univ _, hS⟩, hd⟩
  have h1 := (card_le_card hsub).trans card_biUnion_le
  rw [card_univ, Fintype.card_fun, Fintype.card_bool] at h1
  have h2 : ∑ S ∈ powersetCard k (univ : Finset (Fin n)), #{T : Tour n | ¬ Dominated T S} =
      n.choose k * ((2 ^ k - 1) ^ (n - k) * 2 ^ (N - (n - k) * k)) := by
    rw [sum_const_nat (m := (2 ^ k - 1) ^ (n - k) * 2 ^ (N - (n - k) * k)), card_powersetCard,
      card_univ, Fintype.card_fin]
    intro S hS
    rw [mem_powersetCard] at hS
    rw [card_not_dominated, hS.2]
  rw [h2] at h1
  have hle : (n - k) * k ≤ N := by
    rcases le_or_gt k n with hk | hk
    · obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := k)
        (by rw [card_univ, Fintype.card_fin]; exact hk)
      have := cross_le S
      rwa [hS] at this
    · rw [Nat.sub_eq_zero_of_le hk.le, zero_mul]; exact Nat.zero_le _
  have h3 : 2 ^ N = 2 ^ (N - (n - k) * k) * 2 ^ ((n - k) * k) := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [h3, ← mul_assoc, mul_comm (n.choose k * _)] at h1
  exact absurd (Nat.le_of_mul_le_mul_left h1 (Nat.two_pow_pos _)) (not_le.2 h)


/-- Every pair of players among `21` can be jointly beaten by a third, in some tournament. -/
theorem exists_schutte_two_21 : ∃ T : Tour 21, ∀ S : Finset (Fin 21), #S = 2 → Dominated T S :=
  exists_schutte (by rw [show Nat.choose 21 2 = 210 by rfl]; norm_num)

end Tournament
