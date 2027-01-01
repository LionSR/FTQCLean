/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Redundancy.PackedWeight
import FTQCLean.FT.Readout.Clocks.Crossings
import Mathlib.Combinatorics.Hall.Basic

/-!
# Choosing locations for independent changes of crossing parity

For each pair of rows, choose a site with anticommuting letters
and one private site for each endpoint. Swapping a shared and a
private gate will later let us change this sign without changing
the load at either tick. Two private sites handle the diagonal.
The choices for distinct pairs have disjoint site sets.
-/

open Finset StabCode

namespace PauliReadout

variable {ι : Type*} [Fintype ι] {r n w : ℕ} {M : Fin r → Pauli ι}

/-- The two letters anticommute exactly when the local bit is one. -/
def localBit (P Q : Pauli ι) (i : ι) : F2 := P.z i * Q.x i + Q.z i * P.x i

theorem localBit_left {P Q : Pauli ι} {i : ι} (hb : localBit P Q i ≠ 0) :
    i ∈ P.support := by
  by_contra hh
  simp only [GenPauli.mem_support, not_or, not_not] at hh
  simp [localBit, hh.1, hh.2] at hb

theorem localBit_right {P Q : Pauli ι} {i : ι} (hb : localBit P Q i ≠ 0) :
    i ∈ Q.support :=
  localBit_left (Q := P) (by simpa [localBit, add_comm] using hb)

/-- Sites where the order of the two gates matters. -/
def clashes (P Q : Pauli ι) := univ.filter fun i => localBit P Q i = 1

/-- At any site the three labels `P,Q,P+Q` have at most two
nonzero letters unless the local crossing sign is nontrivial. -/
theorem weight_clashes (P Q : Pauli ι) :
    P.weight + Q.weight + (P.toSymp + Q.toSymp).weight ≤
      2 * Fintype.card ι + #(clashes P Q) := by
  simp only [GenPauli.weight_def, Symp.weight_eq_sum, clashes, card_filter]
  have hh : 2 * Fintype.card ι = ∑ _i : ι, 2 := by simp [mul_comm]
  rw [hh, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hb : ∀ a b c d : F2, (if a ≠ 0 ∨ b ≠ 0 then 1 else 0) +
      (if c ≠ 0 ∨ d ≠ 0 then 1 else 0) + (if a + c ≠ 0 ∨ b + d ≠ 0 then 1 else 0) ≤
      2 + (if b * c + d * a = 1 then 1 else 0) := by decide
  exact hb (P.x i) (P.z i) (Q.x i) (Q.z i)

/-- Any two independent rows have many opportunities to exchange
their order at the upper end of a check budget. -/
theorem packed_clashes {N : Fin r → Pauli (Fin n)} {S : StabCode (Fin n)}
    (h : PackedWeight n r w) (hd : S.DistGE 3) (hk : n - r ≤ S.numLogical)
    (hm : S.IsBasis N) {j k : Fin r} (hne : j ≠ k) :
    3 * w ≤ 2 * n + #(clashes (N j) (N k)) := by
  have hh := weight_clashes (N j) (N k)
  rw [Fintype.card_fin] at hh
  have hi := GenPauli.isIndependent_iff.mp hm.isIndependent
  have ht := h.floor hd hk (S.hat.add_mem (toSymp_mem_hat (hm.isGeneratedBy.mem j))
    (toSymp_mem_hat (hm.isGeneratedBy.mem k))) (fun he => hne
      (hi.injective (F2.vec_add_eq_zero_iff.mp he)))
  have := h.row hd hk hm j
  have := h.row hd hk hm k
  omega

/-- Index `(k,true)` selects the common site, `(k,false)` the
private site in row `j`. Only transposed common sites coincide. -/
structure SwitchSites (M : Fin r → Pauli ι) where
  site : Fin r → (Fin r × Bool) → ι
  mem : ∀ j u, site j u ∈ (M j).support
  same : ∀ j k, site j (k, true) = site k (j, true)
  bit : ∀ j k, j < k → localBit (M j) (M k) (site j (k, true)) = 1
  unique : ∀ j k u v, site j u = site k v →
    (j = k ∧ u = v) ∨ (u = (k, true) ∧ v = (j, true))

namespace SwitchSites

variable (p : SwitchSites M)

theorem inj (j : Fin r) : Function.Injective (p.site j) := by
  intro u v he
  rcases p.unique _ _ _ _ he with hs | hs
  · exact hs.2
  exact hs.1.trans hs.2.symm

variable [DecidableEq ι]

def block (j : Fin r) : Finset ι := univ.image (p.site j)

def allSites : Finset ι := univ.biUnion p.block

theorem block_size (j : Fin r) : #(p.block j) = 2 * r := by
  rw [block, card_image_of_injective _ (p.inj j)]
  simp [mul_comm]

theorem size : #p.allSites ≤ 2 * r ^ 2 := by
  refine card_biUnion_le.trans ?_
  simp only [p.block_size, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  exact le_of_eq (by ring)

theorem belongs (j : Fin r) : p.block j ⊆ (M j).support :=
  image_subset_iff.mpr fun u _ => p.mem j u

theorem includes (j : Fin r) : p.block j ⊆ p.allSites :=
  subset_biUnion_of_mem p.block (mem_univ j)

/-- Additional exclusion lists on the private and shared sites.
A common site can tolerate a larger load because two gates there
will be scheduled outside the ordinary clock. -/
theorem exists_avoiding (U V : Finset ι)
    (hw : ∀ j, 2 * r ^ 2 ≤ #((M j).support \ U))
    (hc : ∀ j k, j < k → 2 * r ^ 2 ≤ #(clashes (M j) (M k) \ V)) :
    ∃ p : SwitchSites M, ∀ j u, if u.2 = true ∧ j ≠ u.1 then
      p.site j u ∉ V else p.site j u ∉ U := by
  classical
  let A := Fin r × Fin r × Bool
  let W : A → Finset ι := fun x => if x.1 < x.2.1 ∧ x.2.2 = true then
    clashes (M x.1) (M x.2.1) \ V else (M x.1).support \ U
  have hh (X : Finset A) : #X ≤ #(X.biUnion W) := by
    rcases X.eq_empty_or_nonempty with he | ⟨x, hx⟩
    · simp [he]
    have hl : Fintype.card A = 2 * r ^ 2 := by simp [A, sq]; ring
    refine (card_le_univ X).trans (hl.le.trans (le_trans ?_
      (card_le_card (subset_biUnion_of_mem W hx))))
    unfold W
    split
    · exact hc _ _ (by tauto)
    exact hw _
  obtain ⟨f, hf, hm⟩ := (all_card_le_biUnion_card_iff_exists_injective W).mp hh
  let ix : Fin r → (Fin r × Bool) → A := fun j u =>
    if u.2 = true ∧ u.1 < j then (u.1, j, true) else (j, u)
  let site := fun j u => f (ix j u)
  have hs (j k : Fin r) (hj : j < k) :
      localBit (M j) (M k) (f (j, k, true)) = 1 := by
    have ht := hm (j, k, true)
    simp only [W, hj, and_self, ↓reduceIte, mem_sdiff, clashes, mem_filter] at ht
    exact ht.1.2
  have he (x : A) : if x.1 < x.2.1 ∧ x.2.2 = true then f x ∉ V else f x ∉ U := by
    have ht := hm x
    unfold W at ht
    split <;> rename_i h
    · rw [ite_eq_left h] at ht
      exact (mem_sdiff.mp ht).2
    rw [ite_eq_right h] at ht
    exact (mem_sdiff.mp ht).2
  have hp (j : Fin r) (u : Fin r × Bool) : if u.2 = true ∧ j ≠ u.1 then
      site j u ∉ V else site j u ∉ U := by
    rcases u with ⟨k, a⟩
    rcases lt_trichotomy j k with hl | rfl | hl
    · simpa [site, ix, hl, hl.ne, hl.not_gt] using he (j, k, a)
    · simpa [site, ix] using he (j, j, a)
    cases a
    · simpa [site, ix] using he (j, k, false)
    simpa [site, ix, hl, hl.ne'] using he (k, j, true)
  refine ⟨⟨site, ?_, ?_, ?_, ?_⟩, hp⟩
  · rintro j ⟨k, b⟩
    dsimp only [site, ix]
    split
    · rename_i h
      exact localBit_right (ne_zero_of_eq_one (hs k j h.2))
    by_cases h : j < k ∧ b = true
    · obtain ⟨hlt, rfl⟩ := h
      exact localBit_left (ne_zero_of_eq_one (hs j k hlt))
    have ht := hm (j, k, b)
    simp only [W, h, ↓reduceIte, mem_sdiff] at ht
    exact ht.1
  · intro j k
    rcases lt_trichotomy j k with hl | rfl | hl
    · simp [site, ix, hl, hl.not_gt]
    · rfl
    simp [site, ix, hl, hl.not_gt]
  · intro j k hj
    simpa [site, ix, hj.not_gt] using hs j k hj
  rintro j k ⟨l, b⟩ ⟨m, a⟩ he
  have hh' := hf he
  dsimp only [ix] at hh'
  split_ifs at hh' <;> simp only [Prod.mk.injEq] at hh' ⊢ <;> grind

omit [DecidableEq ι] in
/-- A uniform sufficient condition for simultaneous choices. -/
theorem exists_of_clashes (hw : ∀ j, 2 * r ^ 2 ≤ (M j).weight)
    (hc : ∀ j k, j < k → 2 * r ^ 2 ≤ #(clashes (M j) (M k))) :
    Nonempty (SwitchSites M) := by
  classical
  obtain ⟨p, _⟩ := exists_avoiding (M := M) ∅ ∅ (by simpa [GenPauli.weight_eq_card_support]
    using hw) (by simpa using hc)
  exact ⟨p⟩

end SwitchSites
end PauliReadout
