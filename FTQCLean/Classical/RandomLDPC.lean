/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Linear
import FTQCLean.Stabilizer.HGP
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.Field.GeomSum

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
      rw [this]; exact iff_of_true (e ⟨a, ha⟩).property ha
    · have : τ a = f ⟨a, ha⟩ := by simp [τ, Equiv.subtypeCongr, ha]
      rw [this]; exact iff_of_false (f ⟨a, ha⟩).property ha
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

/-! ### A fixed support -/

section Support

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] {c r : ℕ}

/-- **Events on the image of a support.** For any property `P` of subsets of the check sockets,
the configurations under which the image of the sockets of `S` has `P` number
`#{T | P T} n! / C(n, |S| c)`. -/
theorem card_config_mul_choose (hcard : Fintype.card α * c = Fintype.card β * r)
    (S : Finset α) (P : Finset (β × Fin r) → Prop) [DecidablePred P] :
    #{σ : α × Fin c ≃ β × Fin r | P ((S ×ˢ (univ : Finset (Fin c))).map σ.toEmbedding)} *
        (Fintype.card β * r).choose (#S * c) =
      #{T ∈ powersetCard (#S * c) (univ : Finset (β × Fin r)) | P T} *
        (Fintype.card β * r).factorial := by
  set X : Finset (α × Fin c) := S ×ˢ univ
  have hX : #X = #S * c := by rw [card_product, card_univ, Fintype.card_fin]
  have hPQ : Fintype.card (α × Fin c) = Fintype.card (β × Fin r) := by
    simp only [Fintype.card_prod, Fintype.card_fin, hcard]
  have hQ : Fintype.card (β × Fin r) = Fintype.card β * r := by
    rw [Fintype.card_prod, Fintype.card_fin]
  set 𝒯 : Finset (Finset (β × Fin r)) := {T ∈ powersetCard (#S * c) univ | P T}
  have hE : ({σ : α × Fin c ≃ β × Fin r | P (X.map σ.toEmbedding)} : Finset _) =
      ({σ : α × Fin c ≃ β × Fin r | X.map σ.toEmbedding ∈ 𝒯} : Finset _) := by
    ext σ
    simp only [mem_filter, mem_univ, true_and, 𝒯, mem_powersetCard, subset_univ, card_map, hX]
  rw [hE]
  have hsum : #{σ : α × Fin c ≃ β × Fin r | X.map σ.toEmbedding ∈ 𝒯} =
      ∑ T ∈ 𝒯, #{σ : α × Fin c ≃ β × Fin r | X.map σ.toEmbedding = T} := by
    rw [card_eq_sum_card_fiberwise (f := fun σ : α × Fin c ≃ β × Fin r => X.map σ.toEmbedding)
      (s := ({σ : α × Fin c ≃ β × Fin r | X.map σ.toEmbedding ∈ 𝒯} : Finset _)) (t := 𝒯)
      fun σ hσ => (mem_filter.1 hσ).2]
    refine sum_congr rfl fun T hT => congrArg card ?_
    ext σ
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hT, h⟩⟩
  have hf : ∀ T ∈ 𝒯, #{σ : α × Fin c ≃ β × Fin r | X.map σ.toEmbedding = T} *
      (Fintype.card β * r).choose (#S * c) = (Fintype.card β * r).factorial := by
    intro T hT
    have hTc : #T = #X := by rw [hX]; exact (mem_powersetCard.1 (mem_filter.1 hT).1).2
    have := card_map_eq_mul_choose hPQ X hTc
    rwa [hQ, hX] at this
  rw [hsum, sum_mul, sum_congr rfl hf, sum_const, smul_eq_mul]

/-- **A fixed support is rarely a codeword.** Let `S` have `|S| c = 2 h` sockets. The
configurations under which every check receives an even number of them number at most
`n! C(|β|, h) C(h r, 2 h) / C(n, 2 h)`, where `n = |β| r` is the number of sockets. -/
theorem card_evenConfig_mul_choose_le (hcard : Fintype.card α * c = Fintype.card β * r)
    (S : Finset α) {h : ℕ} (hL : #S * c = 2 * h) (hh : h ≤ Fintype.card β) :
    #{σ : α × Fin c ≃ β × Fin r | ∀ i, Even #{p ∈ S ×ˢ (univ : Finset (Fin c)) | (σ p).1 = i}} *
        (Fintype.card β * r).choose (2 * h) ≤
      (Fintype.card β * r).factorial * ((Fintype.card β).choose h * (h * r).choose (2 * h)) := by
  have hfib : ∀ σ : α × Fin c ≃ β × Fin r, ∀ i,
      #{p ∈ S ×ˢ (univ : Finset (Fin c)) | (σ p).1 = i} =
        #{q ∈ (S ×ˢ (univ : Finset (Fin c))).map σ.toEmbedding | q.1 = i} := by
    intro σ i
    rw [filter_map, card_map]
    rfl
  have key := card_config_mul_choose hcard S fun T => ∀ i, Even #{q ∈ T | q.1 = i}
  simp only [hL] at key
  simp only [hfib]
  rw [key, mul_comm]
  exact Nat.mul_le_mul_left _ (card_evenFibres_le hh)

/-- **Union bound over light supports.** If every support `S` with `1 ≤ |S| < D` is a codeword for
at most `g |S|` configurations, then at most `∑_{w=1}^{D-1} C(|α|, w) g w` configurations have a
nonzero codeword of weight below `D`. -/
theorem card_lowWeight_le (D : ℕ) (g : ℕ → ℝ)
    (hg : ∀ S : Finset α, 1 ≤ #S → #S < D →
      (#{σ : α × Fin c ≃ β × Fin r |
        ∀ i, Even #{p ∈ S ×ˢ (univ : Finset (Fin c)) | (σ p).1 = i}} : ℝ) ≤ g #S) :
    (#{σ : α × Fin c ≃ β × Fin r |
        ∃ x : α → F2, x ≠ 0 ∧ hammingNorm x < D ∧ ldpcCheck σ *ᵥ x = 0} : ℝ) ≤
      ∑ w ∈ Icc 1 (D - 1), ((Fintype.card α).choose w : ℝ) * g w := by
  set E : Finset α → Finset (α × Fin c ≃ β × Fin r) := fun S =>
    {σ | ∀ i, Even #{p ∈ S ×ˢ (univ : Finset (Fin c)) | (σ p).1 = i}}
  have hsub : ({σ : α × Fin c ≃ β × Fin r |
      ∃ x : α → F2, x ≠ 0 ∧ hammingNorm x < D ∧ ldpcCheck σ *ᵥ x = 0} : Finset _) ⊆
      (Icc 1 (D - 1)).biUnion fun w => (powersetCard w (univ : Finset α)).biUnion E := by
    intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ
    obtain ⟨x, hx0, hxD, hx⟩ := hσ
    set S : Finset α := {j | x j ≠ 0}
    have hS : #S = hammingNorm x := rfl
    have hS1 : 1 ≤ #S := by rw [hS]; exact hammingNorm_pos_iff.2 hx0
    refine mem_biUnion.2 ⟨#S, mem_Icc.2 ⟨hS1, by omega⟩, mem_biUnion.2 ⟨S,
      mem_powersetCard.2 ⟨subset_univ _, rfl⟩, mem_filter.2 ⟨mem_univ _, fun i => ?_⟩⟩⟩
    have := (ldpcCheck_mulVec_eq_zero_iff σ x).1 hx i
    convert this using 2
    ext p
    simp [S]
  have hcard := card_le_card hsub
  have h1 : (#((Icc 1 (D - 1)).biUnion fun w => (powersetCard w (univ : Finset α)).biUnion E) :
      ℝ) ≤ ∑ w ∈ Icc 1 (D - 1), ∑ S ∈ powersetCard w (univ : Finset α), (#(E S) : ℝ) := by
    refine (Nat.cast_le.2 card_biUnion_le).trans ?_
    push_cast
    exact sum_le_sum fun w _ => by exact_mod_cast card_biUnion_le
  refine (Nat.cast_le.2 hcard).trans (h1.trans (sum_le_sum fun w hw => ?_))
  rw [mem_Icc] at hw
  calc ∑ S ∈ powersetCard w (univ : Finset α), (#(E S) : ℝ)
      ≤ ∑ _S ∈ powersetCard w (univ : Finset α), g w := by
        refine sum_le_sum fun S hS => ?_
        have hSw := (mem_powersetCard.1 hS).2
        have := hg S (by omega) (by omega)
        rwa [hSw] at this
    _ = _ := by rw [sum_const, card_powersetCard, card_univ, nsmul_eq_mul]

end Support

/-! ### Binomial estimates -/

theorem descFactorial_mul_pow_le {a b : ℕ} (hab : a ≤ b) (L : ℕ) :
    a.descFactorial L * b ^ L ≤ b.descFactorial L * a ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    have key : (a - L) * b ≤ (b - L) * a := by
      rcases le_or_gt L a with hL | hL
      · obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le hL
        obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le (hL.trans hab)
        simp only [Nat.add_sub_cancel_left]
        nlinarith
      · rw [Nat.sub_eq_zero_of_le hL.le, zero_mul]; exact Nat.zero_le _
    calc (a - L) * a.descFactorial L * (b ^ L * b)
        = ((a - L) * b) * (a.descFactorial L * b ^ L) := by ring
      _ ≤ ((b - L) * a) * (b.descFactorial L * a ^ L) := Nat.mul_le_mul key ih
      _ = (b - L) * b.descFactorial L * (a ^ L * a) := by ring

/-- `C(a, L) / C(b, L) ≤ (a / b)^L` for `a ≤ b`. -/
theorem choose_mul_pow_le {a b : ℕ} (hab : a ≤ b) (L : ℕ) :
    a.choose L * b ^ L ≤ b.choose L * a ^ L := by
  have h := descFactorial_mul_pow_le hab L
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    mul_assoc, mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.factorial_pos L)

/-- `C(n, k) ≤ (3 n / k)^k`. -/
theorem choose_le_three_mul_div_pow (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (n.choose k : ℝ) ≤ (3 * n / k) ^ k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / k.factorial := Nat.choose_le_pow_div k n
  have h2 : (k : ℝ) ^ k / k.factorial ≤ 3 ^ k := by
    refine (Real.pow_div_factorial_le_exp _ hk0.le k).trans ?_
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le k
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have h3 : (1 : ℝ) / k.factorial ≤ 3 ^ k / k ^ k := by
    rw [div_le_div_iff₀ hf (by positivity), one_mul]
    rw [div_le_iff₀ hf] at h2
    linarith
  calc (n.choose k : ℝ) ≤ (n : ℝ) ^ k * (1 / k.factorial) := by rwa [mul_one_div]
    _ ≤ (n : ℝ) ^ k * (3 ^ k / k ^ k) := by gcongr
    _ = (3 * n / k) ^ k := by rw [div_pow, mul_pow]; ring

/-- The union-bound term: `C(A, w) C(B, h) (h / B)^{2h} ≤ (3 A / w)^w (3 h / B)^h`. -/
theorem choose_mul_choose_mul_pow_le (A B : ℕ) {w h : ℕ} (hw : 1 ≤ w) (hh : 1 ≤ h) (hB : 0 < B) :
    (A.choose w : ℝ) * B.choose h * ((h : ℝ) / B) ^ (2 * h) ≤
      (3 * A / w) ^ w * (3 * h / B) ^ h := by
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  have e : (3 * B / h : ℝ) ^ h * ((h : ℝ) / B) ^ (2 * h) = (3 * h / B) ^ h := by
    rw [pow_mul, ← mul_pow]
    congr 1
    field_simp
  calc (A.choose w : ℝ) * B.choose h * ((h : ℝ) / B) ^ (2 * h)
      ≤ (3 * A / w) ^ w * (3 * B / h) ^ h * ((h : ℝ) / B) ^ (2 * h) := by
        gcongr
        · exact choose_le_three_mul_div_pow A hw
        · exact choose_le_three_mul_div_pow B hh
    _ = (3 * A / w) ^ w * (3 * h / B) ^ h := by rw [mul_assoc, e]

section Prob

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] {c r : ℕ}

/-- **The probability that a fixed support is a codeword**, as a real bound:
at most `n! C(|β|, h) (h / |β|)^{2h}` configurations, where `|S| c = 2 h`. -/
theorem card_evenConfig_le (hcard : Fintype.card α * c = Fintype.card β * r) (hr : 2 ≤ r)
    (S : Finset α) {h : ℕ} (hL : #S * c = 2 * h) (hh : h ≤ Fintype.card β)
    (hβ : 0 < Fintype.card β) :
    (#{σ : α × Fin c ≃ β × Fin r |
        ∀ i, Even #{p ∈ S ×ˢ (univ : Finset (Fin c)) | (σ p).1 = i}} : ℝ) ≤
      (Fintype.card β * r).factorial * ((Fintype.card β).choose h *
        ((h : ℝ) / Fintype.card β) ^ (2 * h)) := by
  set B := Fintype.card β
  have h1 := card_evenConfig_mul_choose_le hcard S hL hh
  have hle : h * r ≤ B * r := Nat.mul_le_mul_right _ hh
  have h2 := choose_mul_pow_le hle (2 * h)
  have h2h : 2 * h ≤ B * r := by
    have h3 : B * 2 ≤ B * r := Nat.mul_le_mul_left B hr
    omega
  have hC : (0 : ℝ) < (B * r).choose (2 * h) := by exact_mod_cast Nat.choose_pos h2h
  have hBr : (0 : ℝ) < (B : ℝ) * r := by positivity
  set E := #{σ : α × Fin c ≃ β × Fin r |
    ∀ i, Even #{p ∈ S ×ˢ (univ : Finset (Fin c)) | (σ p).1 = i}}
  have h1' : (E : ℝ) * (B * r).choose (2 * h) ≤
      (B * r).factorial * (B.choose h * (h * r).choose (2 * h)) := by exact_mod_cast h1
  have h2' : ((h * r).choose (2 * h) : ℝ) * ((B : ℝ) * r) ^ (2 * h) ≤
      (B * r).choose (2 * h) * ((h : ℝ) * r) ^ (2 * h) := by exact_mod_cast h2
  have hratio : ((h * r).choose (2 * h) : ℝ) ≤
      (B * r).choose (2 * h) * ((h : ℝ) / B) ^ (2 * h) := by
    have e : ((h : ℝ) / B) ^ (2 * h) = ((h : ℝ) * r) ^ (2 * h) / ((B : ℝ) * r) ^ (2 * h) := by
      rw [← div_pow]; congr 1; field_simp
    rw [e, mul_div_assoc', le_div_iff₀ (by positivity)]
    exact h2'
  have : (E : ℝ) * (B * r).choose (2 * h) ≤
      ((B * r).factorial * (B.choose h * ((h : ℝ) / B) ^ (2 * h))) * (B * r).choose (2 * h) := by
    refine h1'.trans ?_
    have hf : (0 : ℝ) ≤ (B * r).factorial := by positivity
    have hb : (0 : ℝ) ≤ B.choose h := by positivity
    calc ((B * r).factorial : ℝ) * (B.choose h * (h * r).choose (2 * h))
        ≤ (B * r).factorial * (B.choose h *
          ((B * r).choose (2 * h) * ((h : ℝ) / B) ^ (2 * h))) := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_right this hC

end Prob

/-! ### Good configurations exist -/

/-- The design distance `16 t / 200 + 1` of the `(8, 16)`-regular ensemble on `16 t` bits. -/
def ldpcDist (t : ℕ) : ℕ := 16 * t / 200 + 1

theorem geom_eighth_le (W : ℕ) : ∑ w ∈ Icc 1 W, (1 / 8 : ℝ) ^ w ≤ 1 / 7 := by
  have h := geom_sum_Ico_le_of_lt_one (x := (1 / 8 : ℝ)) (m := 1) (n := W + 1) (by norm_num)
    (by norm_num)
  have e : Icc 1 W = Ico 1 (W + 1) := rfl
  rw [e]
  refine h.trans (le_of_eq ?_)
  norm_num

theorem inner_bits_le {t w : ℕ} (hw : 1 ≤ w) (hwt : 25 * w ≤ 2 * t) :
    (3 * ((16 * t : ℕ) : ℝ) / w) * (3 * ((4 * w : ℕ) : ℝ) / ((8 * t : ℕ) : ℝ)) ^ 4 ≤ 1 / 8 := by
  have hw0 : (0 : ℝ) < w := by exact_mod_cast hw
  have ht0 : (0 : ℝ) < t := by have : 1 ≤ t := by omega
                               exact_mod_cast this
  push_cast
  have e : 3 * (16 * (t : ℝ)) / w * (3 * (4 * w) / (8 * t)) ^ 4 = 243 * w ^ 3 / t ^ 3 := by
    field_simp; ring
  rw [e, div_le_div_iff₀ (by positivity) (by norm_num)]
  have h1 : (25 * (w : ℝ)) ^ 3 ≤ (2 * t) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast hwt) 3
  rw [mul_pow, mul_pow] at h1
  norm_num at h1
  nlinarith [pow_pos hw0 3]

theorem inner_checks_le {t w : ℕ} (hw : 1 ≤ w) (hwt : 25 * w ≤ 2 * t) :
    (3 * ((8 * t : ℕ) : ℝ) / w) * (3 * ((8 * w : ℕ) : ℝ) / ((16 * t : ℕ) : ℝ)) ^ 8 ≤ 1 / 8 := by
  have hw0 : (0 : ℝ) < w := by exact_mod_cast hw
  have ht0 : (0 : ℝ) < t := by have : 1 ≤ t := by omega
                               exact_mod_cast this
  push_cast
  have e : 3 * (8 * (t : ℝ)) / w * (3 * (8 * w) / (16 * t)) ^ 8 =
      157464 * w ^ 7 / (256 * t ^ 7) := by
    field_simp; ring
  rw [e, div_le_div_iff₀ (by positivity) (by norm_num)]
  have h1 : (25 * (w : ℝ)) ^ 7 ≤ (2 * t) ^ 7 :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast hwt) 7
  rw [mul_pow, mul_pow] at h1
  norm_num at h1
  nlinarith [pow_pos hw0 7]

/-- **Most `(8, 16)`-regular configurations give good codes.** The configurations on `16 t` bits
and `8 t` checks with a nonzero codeword of weight below `16 t / 200 + 1` number at most
`n! / 7`, where `n = 128 t`. -/
theorem card_lowWeight_bits_le {t : ℕ} (ht : 1 ≤ t) :
    (#{σ : Fin (16 * t) × Fin 8 ≃ Fin (8 * t) × Fin 16 |
        ∃ x : Fin (16 * t) → F2, x ≠ 0 ∧ hammingNorm x < ldpcDist t ∧
          ldpcCheck σ *ᵥ x = 0} : ℝ) ≤ (8 * t * 16).factorial / 7 := by
  have hcard : Fintype.card (Fin (16 * t)) * 8 = Fintype.card (Fin (8 * t)) * 16 := by
    simp only [Fintype.card_fin]; ring
  set n := (8 * t * 16).factorial
  refine (card_lowWeight_le (ldpcDist t) (fun w => n * ((8 * t).choose (4 * w) *
    (((4 * w : ℕ) : ℝ) / ((8 * t : ℕ) : ℝ)) ^ (2 * (4 * w)))) fun S hS hSD => ?_).trans ?_
  · have := card_evenConfig_le (c := 8) (r := 16) hcard (by norm_num) S (h := 4 * #S)
      (by ring) (by unfold ldpcDist at hSD; simp only [Fintype.card_fin]; omega)
      (by simp only [Fintype.card_fin]; omega)
    simpa only [Fintype.card_fin] using this
  · rw [Fintype.card_fin]
    have hterm : ∀ w ∈ Icc 1 (ldpcDist t - 1), ((16 * t).choose w : ℝ) * (n *
        ((8 * t).choose (4 * w) * (((4 * w : ℕ) : ℝ) / ((8 * t : ℕ) : ℝ)) ^ (2 * (4 * w)))) ≤
        n * (1 / 8) ^ w := by
      intro w hw
      rw [mem_Icc] at hw
      have hwt : 25 * w ≤ 2 * t := by
        have := hw.2; unfold ldpcDist at this
        have : w * 200 ≤ 16 * t := (Nat.le_div_iff_mul_le (by norm_num)).1 (by omega)
        omega
      have hb := choose_mul_choose_mul_pow_le (16 * t) (8 * t) hw.1 (h := 4 * w) (by omega)
        (by omega)
      have hin := inner_bits_le hw.1 hwt
      have hpow : (3 * ((16 * t : ℕ) : ℝ) / w) ^ w * (3 * ((4 * w : ℕ) : ℝ) / ((8 * t : ℕ) : ℝ))
          ^ (4 * w) ≤ (1 / 8) ^ w := by
        rw [pow_mul, ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (by rw [mul_comm 4 w, pow_mul] at *; exact hin) w
      have hn : (0 : ℝ) ≤ n := by positivity
      calc ((16 * t).choose w : ℝ) * (n *
            ((8 * t).choose (4 * w) * (((4 * w : ℕ) : ℝ) / ((8 * t : ℕ) : ℝ)) ^ (2 * (4 * w))))
          = n * (((16 * t).choose w : ℝ) * (8 * t).choose (4 * w) *
            (((4 * w : ℕ) : ℝ) / ((8 * t : ℕ) : ℝ)) ^ (2 * (4 * w))) := by ring
        _ ≤ n * (1 / 8) ^ w := by gcongr; exact hb.trans hpow
    refine (sum_le_sum hterm).trans ?_
    rw [← mul_sum]
    have := geom_eighth_le (ldpcDist t - 1)
    have hn : (0 : ℝ) ≤ n := by positivity
    calc (n : ℝ) * ∑ w ∈ Icc 1 (ldpcDist t - 1), (1 / 8 : ℝ) ^ w ≤ n * (1 / 7) := by gcongr
      _ = n / 7 := by ring

/-- **The transposed ensemble.** The configurations from `8 t` checks to `16 t` bits whose check
matrix has a nonzero kernel vector of weight below `16 t / 200 + 1` number at most `n! / 7`. -/
theorem card_lowWeight_checks_le {t : ℕ} (ht : 1 ≤ t) :
    (#{τ : Fin (8 * t) × Fin 16 ≃ Fin (16 * t) × Fin 8 |
        ∃ y : Fin (8 * t) → F2, y ≠ 0 ∧ hammingNorm y < ldpcDist t ∧
          ldpcCheck τ *ᵥ y = 0} : ℝ) ≤ (16 * t * 8).factorial / 7 := by
  have hcard : Fintype.card (Fin (8 * t)) * 16 = Fintype.card (Fin (16 * t)) * 8 := by
    simp only [Fintype.card_fin]; ring
  set n := (16 * t * 8).factorial
  refine (card_lowWeight_le (ldpcDist t) (fun w => n * ((16 * t).choose (8 * w) *
    (((8 * w : ℕ) : ℝ) / ((16 * t : ℕ) : ℝ)) ^ (2 * (8 * w)))) fun S hS hSD => ?_).trans ?_
  · have := card_evenConfig_le (c := 16) (r := 8) hcard (by norm_num) S (h := 8 * #S)
      (by ring) (by unfold ldpcDist at hSD; simp only [Fintype.card_fin]; omega)
      (by simp only [Fintype.card_fin]; omega)
    simpa only [Fintype.card_fin] using this
  · rw [Fintype.card_fin]
    have hterm : ∀ w ∈ Icc 1 (ldpcDist t - 1), ((8 * t).choose w : ℝ) * (n *
        ((16 * t).choose (8 * w) * (((8 * w : ℕ) : ℝ) / ((16 * t : ℕ) : ℝ)) ^ (2 * (8 * w)))) ≤
        n * (1 / 8) ^ w := by
      intro w hw
      rw [mem_Icc] at hw
      have hwt : 25 * w ≤ 2 * t := by
        have := hw.2; unfold ldpcDist at this
        have : w * 200 ≤ 16 * t := (Nat.le_div_iff_mul_le (by norm_num)).1 (by omega)
        omega
      have hb := choose_mul_choose_mul_pow_le (8 * t) (16 * t) hw.1 (h := 8 * w) (by omega)
        (by omega)
      have hin := inner_checks_le hw.1 hwt
      have hpow : (3 * ((8 * t : ℕ) : ℝ) / w) ^ w * (3 * ((8 * w : ℕ) : ℝ) / ((16 * t : ℕ) : ℝ))
          ^ (8 * w) ≤ (1 / 8) ^ w := by
        rw [pow_mul, ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (by rw [mul_comm 8 w, pow_mul] at *; exact hin) w
      calc ((8 * t).choose w : ℝ) * (n *
            ((16 * t).choose (8 * w) * (((8 * w : ℕ) : ℝ) / ((16 * t : ℕ) : ℝ)) ^ (2 * (8 * w))))
          = n * (((8 * t).choose w : ℝ) * (16 * t).choose (8 * w) *
            (((8 * w : ℕ) : ℝ) / ((16 * t : ℕ) : ℝ)) ^ (2 * (8 * w))) := by ring
        _ ≤ n * (1 / 8) ^ w := by gcongr; exact hb.trans hpow
    refine (sum_le_sum hterm).trans ?_
    rw [← mul_sum]
    have := geom_eighth_le (ldpcDist t - 1)
    calc (n : ℝ) * ∑ w ∈ Icc 1 (ldpcDist t - 1), (1 / 8 : ℝ) ^ w ≤ n * (1 / 7) := by gcongr
      _ = n / 7 := by ring

/-- **Good `(8, 16)`-regular LDPC codes exist** (Gallager). For every `t ≥ 1` there is a
configuration on `16 t` bits and `8 t` checks whose check matrix `H` has no nonzero codeword of
weight at most `16 t / 200`, and neither does `Hᵀ`. -/
theorem exists_good_config {t : ℕ} (ht : 1 ≤ t) :
    ∃ σ : Fin (16 * t) × Fin 8 ≃ Fin (8 * t) × Fin 16,
      (∀ x : Fin (16 * t) → F2, x ≠ 0 → hammingNorm x < ldpcDist t → ldpcCheck σ *ᵥ x ≠ 0) ∧
      (∀ y : Fin (8 * t) → F2, y ≠ 0 → hammingNorm y < ldpcDist t →
        ldpcCheck σ.symm *ᵥ y ≠ 0) := by
  by_contra hall
  push Not at hall
  set Bad1 : Finset (Fin (16 * t) × Fin 8 ≃ Fin (8 * t) × Fin 16) :=
    {σ | ∃ x : Fin (16 * t) → F2, x ≠ 0 ∧ hammingNorm x < ldpcDist t ∧ ldpcCheck σ *ᵥ x = 0}
  set Bad2 : Finset (Fin (16 * t) × Fin 8 ≃ Fin (8 * t) × Fin 16) :=
    {σ | ∃ y : Fin (8 * t) → F2, y ≠ 0 ∧ hammingNorm y < ldpcDist t ∧
      ldpcCheck σ.symm *ᵥ y = 0}
  have hcov : (univ : Finset (Fin (16 * t) × Fin 8 ≃ Fin (8 * t) × Fin 16)) ⊆ Bad1 ∪ Bad2 := by
    intro σ _
    by_cases h1 : σ ∈ Bad1
    · exact mem_union_left _ h1
    · refine mem_union_right _ (mem_filter.2 ⟨mem_univ _, ?_⟩)
      have h1' : ∀ x : Fin (16 * t) → F2, x ≠ 0 → hammingNorm x < ldpcDist t →
          ldpcCheck σ *ᵥ x ≠ 0 := by
        intro x hx hxw hHx
        exact h1 (mem_filter.2 ⟨mem_univ _, x, hx, hxw, hHx⟩)
      obtain ⟨y, hy, hyw, hHy⟩ := hall σ h1'
      exact ⟨y, hy, hyw, hHy⟩
  have h2 : #Bad2 = #{τ : Fin (8 * t) × Fin 16 ≃ Fin (16 * t) × Fin 8 |
      ∃ y : Fin (8 * t) → F2, y ≠ 0 ∧ hammingNorm y < ldpcDist t ∧ ldpcCheck τ *ᵥ y = 0} :=
    card_equiv (Equiv.symmEquiv _ _) fun σ => by
      simp only [Bad2, mem_filter, mem_univ, true_and]
      exact Iff.rfl
  have hb1 := card_lowWeight_bits_le ht
  have hb2 := card_lowWeight_checks_le ht
  rw [← h2] at hb2
  have htot : #(univ : Finset (Fin (16 * t) × Fin 8 ≃ Fin (8 * t) × Fin 16)) =
      (8 * t * 16).factorial := by
    rw [card_univ, Fintype.card_equiv (Fintype.equivOfCardEq (by
      simp only [Fintype.card_prod, Fintype.card_fin]; ring))]
    simp only [Fintype.card_prod, Fintype.card_fin]
    congr 1; ring
  have he : (16 * t * 8).factorial = (8 * t * 16).factorial := by congr 1; ring
  rw [he] at hb2
  have hle := (card_le_card hcov).trans (card_union_le _ _)
  rw [htot] at hle
  have hle' : ((8 * t * 16).factorial : ℝ) ≤ #Bad1 + #Bad2 := by exact_mod_cast hle
  have hpos : (0 : ℝ) < (8 * t * 16).factorial := by exact_mod_cast Nat.factorial_pos _
  linarith

end LinearCode
