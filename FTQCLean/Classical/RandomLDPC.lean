/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Linear
import FTQCLean.Stabilizer.HGP

/-!
# Random LDPC codes from the configuration model

Gallager's ensemble of regular LDPC codes, in the configuration model. Each bit `j : α` has `c`
sockets and each check `i : β` has `r` sockets, with `|α| c = |β| r`. A *configuration* is a
bijection `σ : α × Fin c ≃ β × Fin r` from bit sockets to check sockets. Its check matrix
`ldpcCheck σ` has entry `(i, j)` equal to the number of edges between `i` and `j`, mod 2.
Every column has weight at most `c` and every row at most `r`, and the transpose is the check
matrix of `σ.symm`.

A word `x` has zero syndrome if and only if every check receives an even number of the sockets
of the support of `x` (`LinearCode.ldpcCheck_mulVec_eq_zero_iff`). For a fixed support of size
`w`, the image of its `w c` sockets under a uniform configuration is a uniform `w c`-subset of the
check sockets (`LinearCode.card_map_eq_mul_choose`), and few subsets meet every fibre in an even
number (`LinearCode.card_evenFibres_le`). This gives the probability that a fixed support is a
codeword (`LinearCode.card_evenConfig_mul_choose_le`).

## References

* R. G. Gallager, *Low-density parity-check codes*, MIT Press, 1963.
* T. Richardson and R. Urbanke, *Modern Coding Theory*, Cambridge University Press, 2008, §3.3.
-/

open Finset Matrix

namespace LinearCode

section Config

variable {α β : Type*} {c r : ℕ}

/-- The check matrix of a configuration: entry `(i, j)` is the number of edges between check `i`
and bit `j`, mod 2. -/
def ldpcCheck [DecidableEq β] (σ : α × Fin c ≃ β × Fin r) : Matrix β α F2 :=
  fun i j => ∑ a : Fin c, if (σ (j, a)).1 = i then 1 else 0

theorem ldpcCheck_apply [DecidableEq β] (σ : α × Fin c ≃ β × Fin r) (i : β) (j : α) :
    ldpcCheck σ i j = (#{a : Fin c | (σ (j, a)).1 = i} : F2) := by
  rw [ldpcCheck, sum_boole]

/-- The number of edges between a check and a bit, counted from either side. -/
theorem card_edges_symm [DecidableEq α] [DecidableEq β] (σ : α × Fin c ≃ β × Fin r) (i : β)
    (j : α) :
    #{a : Fin c | (σ (j, a)).1 = i} = #{b : Fin r | (σ.symm (i, b)).1 = j} := by
  refine card_bij' (fun a _ => (σ (j, a)).2) (fun b _ => (σ.symm (i, b)).2) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [mem_filter, mem_univ, true_and] at ha ⊢
    have : (i, (σ (j, a)).2) = σ (j, a) := Prod.ext ha.symm rfl
    rw [this, Equiv.symm_apply_apply]
  · intro b hb
    simp only [mem_filter, mem_univ, true_and] at hb ⊢
    have : (j, (σ.symm (i, b)).2) = σ.symm (i, b) := Prod.ext hb.symm rfl
    rw [this, Equiv.apply_symm_apply]
  · intro a ha
    simp only [mem_filter, mem_univ, true_and] at ha
    have : (i, (σ (j, a)).2) = σ (j, a) := Prod.ext ha.symm rfl
    rw [this, Equiv.symm_apply_apply]
  · intro b hb
    simp only [mem_filter, mem_univ, true_and] at hb
    have : (j, (σ.symm (i, b)).2) = σ.symm (i, b) := Prod.ext hb.symm rfl
    rw [this, Equiv.apply_symm_apply]

/-- The transpose of a configuration's check matrix is the check matrix of the inverse
configuration. -/
theorem ldpcCheck_transpose [DecidableEq α] [DecidableEq β] (σ : α × Fin c ≃ β × Fin r) :
    (ldpcCheck σ)ᵀ = ldpcCheck σ.symm := by
  ext j i
  rw [Matrix.transpose_apply, ldpcCheck_apply, ldpcCheck_apply, card_edges_symm]

/-- Every column of a configuration's check matrix has weight at most `c`. -/
theorem ldpcCheck_colWeightLe [Fintype β] [DecidableEq β] (σ : α × Fin c ≃ β × Fin r) :
    (ldpcCheck σ).ColWeightLe c := by
  intro j
  calc hammingNorm ((ldpcCheck σ).col j)
      ≤ #((univ : Finset (Fin c)).image fun a => (σ (j, a)).1) := by
        refine card_le_card fun i hi => ?_
        simp only [Matrix.col_apply, ldpcCheck] at hi
        rw [mem_image]
        by_contra h
        push Not at h
        exact (mem_filter.1 hi).2 (sum_eq_zero fun a _ => by simp [h a (mem_univ _)])
    _ ≤ #(univ : Finset (Fin c)) := card_image_le
    _ = c := by rw [card_univ, Fintype.card_fin]

/-- Every row of a configuration's check matrix has weight at most `r`. -/
theorem ldpcCheck_rowWeightLe [Fintype α] [DecidableEq β] (σ : α × Fin c ≃ β × Fin r) :
    (ldpcCheck σ).RowWeightLe r := by
  classical
  have h := ldpcCheck_colWeightLe σ.symm
  rw [← ldpcCheck_transpose] at h
  exact h

/-- The syndrome of `x` at check `i` is the parity of the number of sockets of the support of `x`
that land at `i`. -/
theorem ldpcCheck_mulVec [Fintype α] [DecidableEq β] (σ : α × Fin c ≃ β × Fin r) (x : α → F2)
    (i : β) :
    (ldpcCheck σ *ᵥ x) i = (#{p : α × Fin c | x p.1 ≠ 0 ∧ (σ p).1 = i} : F2) := by
  rw [Matrix.mulVec, dotProduct, ← sum_boole, Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [ldpcCheck, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  have hx : x j = 0 ∨ x j = 1 := by
    rcases (x j).eq_zero_or_eq_one with h | h <;> simp [h]
  rcases hx with h | h <;> by_cases hi : (σ (j, a)).1 = i <;> simp [h, hi]

/-- **Codewords of a configuration.** `x` has zero syndrome if and only if every check receives
an even number of the sockets of the support of `x`. -/
theorem ldpcCheck_mulVec_eq_zero_iff [Fintype α] [DecidableEq β] (σ : α × Fin c ≃ β × Fin r)
    (x : α → F2) :
    ldpcCheck σ *ᵥ x = 0 ↔ ∀ i, Even #{p : α × Fin c | x p.1 ≠ 0 ∧ (σ p).1 = i} := by
  constructor
  · intro h i
    have := congrFun h i
    rw [ldpcCheck_mulVec, Pi.zero_apply] at this
    exact (ZMod.natCast_eq_zero_iff_even).1 this
  · intro h
    funext i
    rw [ldpcCheck_mulVec, Pi.zero_apply]
    exact (ZMod.natCast_eq_zero_iff_even).2 (h i)

end Config

/-! ### Uniform images -/

section Image

variable {P Q : Type*} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]

/-- Two subsets of the same size are related by a permutation. -/
theorem exists_perm_map_eq {Q : Type*} [Finite Q] {T T' : Finset Q} (h : #T = #T') :
    ∃ τ : Equiv.Perm Q, T.map τ.toEmbedding = T' := by
  classical
  cases nonempty_fintype Q
  have e : { q // q ∈ T } ≃ { q // q ∈ T' } :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe, h])
  have f : { q // q ∉ T } ≃ { q // q ∉ T' } := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe,
      Fintype.card_coe, h])
  set τ := Equiv.subtypeCongr e f
  have hτ : ∀ a, τ a ∈ T' ↔ a ∈ T := by
    intro a
    by_cases ha : a ∈ T
    · have : τ a = e ⟨a, ha⟩ := by simp [τ, Equiv.subtypeCongr, ha]
      rw [this]; exact iff_of_true (e ⟨a, ha⟩).2 ha
    · have : τ a = f ⟨a, ha⟩ := by simp [τ, Equiv.subtypeCongr, ha]
      rw [this]; exact iff_of_false (f ⟨a, ha⟩).2 ha
  refine ⟨τ, ?_⟩
  ext q
  rw [mem_map_equiv, ← hτ, Equiv.apply_symm_apply]

/-- **Uniform images.** For a fixed `X ⊆ P`, every subset `T ⊆ Q` of size `|X|` is the image of
`X` under exactly `n! / C(n, |X|)` bijections `P ≃ Q`, where `n = |Q|`. -/
theorem card_map_eq_mul_choose (hPQ : Fintype.card P = Fintype.card Q) (X : Finset P)
    {T : Finset Q} (hT : #T = #X) :
    #{σ : P ≃ Q | X.map σ.toEmbedding = T} * (Fintype.card Q).choose #X =
      (Fintype.card Q).factorial := by
  set f : Finset Q → ℕ := fun T => #{σ : P ≃ Q | X.map σ.toEmbedding = T}
  have hconst : ∀ T T' : Finset Q, #T = #T' → f T = f T' := by
    intro T T' h
    obtain ⟨τ, hτ⟩ := exists_perm_map_eq h
    refine card_bij' (fun σ _ => σ.trans τ) (fun σ _ => σ.trans τ.symm) ?_ ?_ ?_ ?_
    · intro σ hσ
      simp only [mem_filter, mem_univ, true_and] at hσ ⊢
      rw [Equiv.trans_toEmbedding, ← Finset.map_map, hσ, hτ]
    · intro σ hσ
      simp only [mem_filter, mem_univ, true_and] at hσ ⊢
      rw [Equiv.trans_toEmbedding, ← Finset.map_map, hσ, ← hτ, Finset.map_map,
        ← Equiv.trans_toEmbedding,
        Equiv.self_trans_symm, Equiv.refl_toEmbedding, map_refl]
    · intro σ _
      ext p; simp
    · intro σ _
      ext p; simp
  obtain ⟨e₀⟩ : Nonempty (P ≃ Q) := ⟨Fintype.equivOfCardEq hPQ⟩
  have hsum : #(univ : Finset (P ≃ Q)) = ∑ T ∈ powersetCard #X (univ : Finset Q), f T :=
    card_eq_sum_card_fiberwise fun σ _ => mem_powersetCard.2 ⟨subset_univ _, card_map _⟩
  have hall : ∀ T ∈ powersetCard #X (univ : Finset Q), f T = f (X.map e₀.toEmbedding) :=
    fun T hT' => hconst _ _ (by rw [card_map, (mem_powersetCard.1 hT').2])
  rw [sum_congr rfl hall, sum_const, card_powersetCard, card_univ, smul_eq_mul, card_univ,
    Fintype.card_equiv e₀, hPQ] at hsum
  have : f T = f (X.map e₀.toEmbedding) := hconst _ _ (by rw [card_map, hT])
  change f T * _ = _
  rw [this, mul_comm, hsum]

end Image

/-! ### Even fibres -/

section Even

variable {β : Type*} [Fintype β] [DecidableEq β] {r : ℕ}

/-- **Few subsets meet every fibre evenly.** The subsets of size `2 h` of `β × Fin r` that meet
every fibre `{i} × Fin r` in an even number number at most `C(|β|, h) C(h r, 2 h)`. -/
theorem card_evenFibres_le {h : ℕ} (hh : h ≤ Fintype.card β) :
    #{T ∈ powersetCard (2 * h) (univ : Finset (β × Fin r)) |
        ∀ i, Even #{q ∈ T | q.1 = i}} ≤
      (Fintype.card β).choose h * (h * r).choose (2 * h) := by
  have hsub : ({T ∈ powersetCard (2 * h) (univ : Finset (β × Fin r)) |
      ∀ i, Even #{q ∈ T | q.1 = i}} : Finset _) ⊆
      (powersetCard h (univ : Finset β)).biUnion fun U =>
        powersetCard (2 * h) (U ×ˢ (univ : Finset (Fin r))) := by
    intro T hT
    rw [mem_filter, mem_powersetCard] at hT
    obtain ⟨⟨-, hTc⟩, heven⟩ := hT
    set U := T.image Prod.fst
    have hU : 2 * #U ≤ #T := by
      rw [card_eq_sum_card_image Prod.fst T, mul_comm, ← smul_eq_mul, ← sum_const]
      refine sum_le_sum fun i hi => ?_
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hi
      have hpos : 0 < #{q' ∈ T | q'.1 = q.1} := card_pos.2 ⟨q, mem_filter.2 ⟨hq, rfl⟩⟩
      obtain ⟨m, hm⟩ := heven q.1
      omega
    obtain ⟨U', hUU', -, hU'c⟩ := exists_subsuperset_card_eq (subset_univ U) (n := h)
      (by omega) (by rw [card_univ]; exact hh)
    refine mem_biUnion.2 ⟨U', mem_powersetCard.2 ⟨subset_univ _, hU'c⟩,
      mem_powersetCard.2 ⟨fun q hq =>
        mem_product.2 ⟨hUU' (mem_image_of_mem _ hq), mem_univ _⟩, hTc⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans (le_of_eq ?_))
  rw [sum_congr rfl fun U hU => by rw [card_powersetCard, card_product, card_univ,
    Fintype.card_fin, (mem_powersetCard.1 hU).2], sum_const, card_powersetCard, card_univ,
    smul_eq_mul]

end Even

end LinearCode
