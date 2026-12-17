/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.RandomLDPC
import FTQCLean.Classical.ExpanderCodes

/-!
# Random configurations are expanders

In the configuration model of `FTQCLean.Classical.RandomLDPC`, the Tanner graph of a random
configuration is a good vertex expander: small sets of bits have many neighbouring checks. A check
hit by exactly one socket of a set `S` of bits is a neighbour of `S` in the Tanner graph of the
check matrix (where double edges cancel), so `S` has at least `2 D - c |S|` neighbours, where `D`
is the number of checks its sockets hit (`LinearCode.two_mul_card_image_le`). Few subsets of the
check sockets hit few checks (`LinearCode.card_smallImage_le`).

For `(16, 32)`-regular configurations on `32 t` bits and `16 t` checks, every set of at most
`t / 10¹⁰` bits has more than `3/4` of the possible `16 |S|` neighbours, and so does every such
set of checks in the transposed graph, for most configurations
(`LinearCode.exists_expanding_config`). By Sipser–Spielman (`ExpanderCode.flipDecode_add`), bit
flipping then corrects every error of weight at most `t / (2 ⋅ 10¹⁰)`, for the code and for its
transpose (`ExpanderCode.exists_flipDecodable_ldpc`).

## References

* M. Sipser and D. A. Spielman, *Expander codes*, IEEE Trans. Inf. Theory 42, 1710 (1996).
* T. Richardson and R. Urbanke, *Modern Coding Theory*, 2008, §8.
-/

open Finset Matrix

namespace LinearCode

/-! ### Unique sockets give neighbours -/

section Nbr

variable {α β : Type*} [Fintype β] [DecidableEq β] {c r : ℕ}

/-- **Neighbours from distinct checks.** The sockets of `S` hit `D` checks; then `S` has at least
`2 D - c |S|` neighbours in the Tanner graph of the check matrix. -/
theorem two_mul_card_image_le (σ : α × Fin c ≃ β × Fin r) (S : Finset α) :
    2 * #((((S ×ˢ (univ : Finset (Fin c))).map σ.toEmbedding)).image Prod.fst) ≤
      #(ExpanderCode.nbr (ldpcCheck σ) S) + #S * c := by
  set T := (S ×ˢ (univ : Finset (Fin c))).map σ.toEmbedding
  set D := T.image Prod.fst
  set cnt : β → ℕ := fun i => #{q ∈ T | q.1 = i}
  set U := {i ∈ D | cnt i = 1}
  have hT : #T = #S * c := by rw [card_map, card_product, card_univ, Fintype.card_fin]
  have hsum : #T = ∑ i ∈ D, cnt i := card_eq_sum_card_image Prod.fst T
  have hpos : ∀ i ∈ D, 1 ≤ cnt i := by
    intro i hi
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hi
    exact card_pos.2 ⟨q, mem_filter.2 ⟨hq, rfl⟩⟩
  have h2 : 2 * #D ≤ #T + #U := by
    have : ∑ _i ∈ D, 2 ≤ ∑ i ∈ D, (cnt i + if cnt i = 1 then 1 else 0) := by
      refine sum_le_sum fun i hi => ?_
      have := hpos i hi
      split_ifs with h <;> omega
    rw [sum_const, smul_eq_mul, sum_add_distrib, ← hsum, sum_boole] at this
    simpa [mul_comm, U] using this
  have hU : U ⊆ ExpanderCode.nbr (ldpcCheck σ) S := by
    intro i hi
    rw [mem_filter] at hi
    obtain ⟨hiD, hi1⟩ := hi
    obtain ⟨q, hq, hqi⟩ := mem_image.1 hiD
    obtain ⟨p, hp, rfl⟩ := mem_map.1 hq
    obtain ⟨hpS, -⟩ := mem_product.1 hp
    rw [ExpanderCode.nbr, mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rw [ExpanderCode.deg]
    refine card_pos.2 ⟨p.1, mem_filter.2 ⟨hpS, ?_⟩⟩
    -- exactly one socket of `p.1` lands at `i`
    have hle : #{a : Fin c | (σ (p.1, a)).1 = i} ≤ cnt i := by
      refine card_le_card_of_injOn (fun a => σ (p.1, a)) (fun a ha => ?_) ?_
      · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha
        simp only [coe_filter, Set.mem_ofPred_eq, T, mem_map_equiv, Equiv.symm_apply_apply,
          mem_product, mem_univ, and_true]
        exact ⟨hpS, ha⟩
      · intro a _ b _ hab
        have := σ.injective hab
        simp only [Prod.mk.injEq, true_and] at this
        exact this
    have hge : 1 ≤ #{a : Fin c | (σ (p.1, a)).1 = i} :=
      card_pos.2 ⟨p.2, mem_filter.2 ⟨mem_univ _, by simpa using hqi⟩⟩
    rw [ldpcCheck_apply]
    have h1 : #{a : Fin c | (σ (p.1, a)).1 = i} = 1 := by omega
    rw [h1]
    exact one_ne_zero
  have := card_le_card hU
  omega

end Nbr

/-! ### Few subsets hit few checks -/

section Small

variable {β : Type*} [Fintype β] [DecidableEq β] {r : ℕ}

/-- The subsets of size `L` of `β × Fin r` meeting at most `k` fibres number at most
`C(|β|, k) C(k r, L)`. -/
theorem card_smallImage_le {k L : ℕ} (hk : k ≤ Fintype.card β) :
    #{T ∈ powersetCard L (univ : Finset (β × Fin r)) | #(T.image Prod.fst) ≤ k} ≤
      (Fintype.card β).choose k * (k * r).choose L := by
  have hsub : ({T ∈ powersetCard L (univ : Finset (β × Fin r)) | #(T.image Prod.fst) ≤ k} :
      Finset _) ⊆ (powersetCard k (univ : Finset β)).biUnion fun U =>
        powersetCard L (U ×ˢ (univ : Finset (Fin r))) := by
    intro T hT
    rw [mem_filter, mem_powersetCard] at hT
    obtain ⟨⟨-, hTc⟩, hU⟩ := hT
    obtain ⟨U', hUU', -, hU'c⟩ := exists_subsuperset_card_eq (subset_univ (T.image Prod.fst))
      (n := k) hU (by rw [card_univ]; exact hk)
    refine mem_biUnion.2 ⟨U', mem_powersetCard.2 ⟨subset_univ _, hU'c⟩,
      mem_powersetCard.2 ⟨fun q hq =>
        mem_product.2 ⟨hUU' (mem_image_of_mem _ hq), mem_univ _⟩, hTc⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans (le_of_eq ?_))
  rw [sum_congr rfl fun U hU => by rw [card_powersetCard, card_product, card_univ,
    Fintype.card_fin, (mem_powersetCard.1 hU).2], sum_const, card_powersetCard, card_univ,
    smul_eq_mul]

end Small

section Config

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

/-- **The image of a fixed support rarely hits few checks**: at most `n! C(|β|, k) (k / |β|)^L`
configurations, where `L = |S| c`. -/
theorem card_smallConfig_le (hcard : Fintype.card α * c = Fintype.card β * r) (S : Finset α)
    {k : ℕ} (hk : k ≤ Fintype.card β) (hL : #S * c ≤ Fintype.card β * r)
    (hβ : 0 < Fintype.card β) (hr : 0 < r) :
    (#{σ : α × Fin c ≃ β × Fin r |
        #(((S ×ˢ (univ : Finset (Fin c))).map σ.toEmbedding).image Prod.fst) ≤ k} : ℝ) ≤
      (Fintype.card β * r).factorial * ((Fintype.card β).choose k *
        ((k : ℝ) / Fintype.card β) ^ (#S * c)) := by
  set B := Fintype.card β
  set L := #S * c
  have h1 := card_config_mul_choose hcard S (fun T => #(T.image Prod.fst) ≤ k)
  have h2 := card_smallImage_le (r := r) (L := L) hk
  have hle : k * r ≤ B * r := Nat.mul_le_mul_right _ hk
  have h3 := choose_mul_pow_le hle L
  have hC : (0 : ℝ) < (B * r).choose L := by exact_mod_cast Nat.choose_pos hL
  set E := #{σ : α × Fin c ≃ β × Fin r |
    #(((S ×ˢ (univ : Finset (Fin c))).map σ.toEmbedding).image Prod.fst) ≤ k}
  have hBr : (0 : ℝ) < (B : ℝ) * r := by positivity
  have h1' : (E : ℝ) * (B * r).choose L ≤ (B * r).factorial * (B.choose k * (k * r).choose L) := by
    have : (E : ℝ) * (B * r).choose L =
        (#{T ∈ powersetCard L (univ : Finset (β × Fin r)) | #(T.image Prod.fst) ≤ k} : ℝ) *
          (B * r).factorial := by exact_mod_cast h1
    rw [this, mul_comm]
    gcongr
    exact_mod_cast h2
  have h3' : ((k * r).choose L : ℝ) * ((B : ℝ) * r) ^ L ≤ (B * r).choose L * ((k : ℝ) * r) ^ L := by
    exact_mod_cast h3
  have hratio : ((k * r).choose L : ℝ) ≤ (B * r).choose L * ((k : ℝ) / B) ^ L := by
    have e : ((k : ℝ) / B) ^ L = ((k : ℝ) * r) ^ L / ((B : ℝ) * r) ^ L := by
      rw [← div_pow]; congr 1; field_simp
    rw [e, mul_div_assoc', le_div_iff₀ (by positivity)]
    exact h3'
  have : (E : ℝ) * (B * r).choose L ≤
      ((B * r).factorial * (B.choose k * ((k : ℝ) / B) ^ L)) * (B * r).choose L := by
    refine h1'.trans ?_
    calc ((B * r).factorial : ℝ) * (B.choose k * (k * r).choose L)
        ≤ (B * r).factorial * (B.choose k * ((B * r).choose L * ((k : ℝ) / B) ^ L)) := by
          gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_right this hC

omit [DecidableEq α] in
/-- **Union bound over small sets.** -/
theorem card_exists_small_le (t : ℕ) {X : Type*} [DecidableEq X]
    (Ev : Finset α → Finset X) (g : ℕ → ℝ)
    (hg : ∀ S : Finset α, 1 ≤ #S → #S ≤ t → (#(Ev S) : ℝ) ≤ g #S) :
    (#((Icc 1 t).biUnion fun w => (powersetCard w (univ : Finset α)).biUnion Ev) : ℝ) ≤
      ∑ w ∈ Icc 1 t, ((Fintype.card α).choose w : ℝ) * g w := by
  refine (Nat.cast_le.2 card_biUnion_le).trans ?_
  push_cast
  refine sum_le_sum fun w hw => ?_
  rw [mem_Icc] at hw
  calc (#((powersetCard w (univ : Finset α)).biUnion Ev) : ℝ)
      ≤ ∑ S ∈ powersetCard w (univ : Finset α), (#(Ev S) : ℝ) := by
        exact_mod_cast card_biUnion_le
    _ ≤ ∑ _S ∈ powersetCard w (univ : Finset α), g w := by
        refine sum_le_sum fun S hS => ?_
        have hSw := (mem_powersetCard.1 hS).2
        have := hg S (by omega) (by omega)
        rwa [hSw] at this
    _ = _ := by rw [sum_const, card_powersetCard, card_univ, nsmul_eq_mul]


/-- **Configurations whose small sets hit few checks.** The configurations under which some set of
at most `T` bits has sockets hitting at most `λ` checks per bit number at most
`∑_w C(|α|, w) n! C(|β|, λ w) (λ w / |β|)^{w c}`. -/
theorem card_badExpansion_le (hcard : Fintype.card α * c = Fintype.card β * r) (T l : ℕ)
    (hT : l * T ≤ Fintype.card β) (hTc : T * c ≤ Fintype.card β * r) (hβ : 0 < Fintype.card β)
    (hr : 0 < r) :
    (#{σ : α × Fin c ≃ β × Fin r | ∃ S : Finset α, 1 ≤ #S ∧ #S ≤ T ∧
        #(((S ×ˢ (univ : Finset (Fin c))).map σ.toEmbedding).image Prod.fst) ≤ l * #S} : ℝ) ≤
      ∑ w ∈ Icc 1 T, ((Fintype.card α).choose w : ℝ) * ((Fintype.card β * r).factorial *
        ((Fintype.card β).choose (l * w) *
          (((l * w : ℕ) : ℝ) / Fintype.card β) ^ (w * c))) := by
  set Ev : Finset α → Finset (α × Fin c ≃ β × Fin r) := fun S =>
    {σ | #(((S ×ˢ (univ : Finset (Fin c))).map σ.toEmbedding).image Prod.fst) ≤ l * #S}
  have hsub : ({σ : α × Fin c ≃ β × Fin r | ∃ S : Finset α, 1 ≤ #S ∧ #S ≤ T ∧
      #(((S ×ˢ (univ : Finset (Fin c))).map σ.toEmbedding).image Prod.fst) ≤ l * #S} :
        Finset _) ⊆ (Icc 1 T).biUnion fun w => (powersetCard w (univ : Finset α)).biUnion Ev := by
    intro σ hσ
    obtain ⟨S, h1, h2, h3⟩ := (mem_filter.1 hσ).2
    exact mem_biUnion.2 ⟨#S, mem_Icc.2 ⟨h1, h2⟩, mem_biUnion.2 ⟨S,
      mem_powersetCard.2 ⟨subset_univ _, rfl⟩, mem_filter.2 ⟨mem_univ _, h3⟩⟩⟩
  refine (Nat.cast_le.2 (card_le_card hsub)).trans (card_exists_small_le T Ev _ fun S h1 h2 => ?_)
  have hk : l * #S ≤ Fintype.card β := (Nat.mul_le_mul_left l h2).trans hT
  have hL : #S * c ≤ Fintype.card β * r := (Nat.mul_le_mul_right c h2).trans hTc
  exact card_smallConfig_le hcard S hk hL hβ hr

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
/-- A bound on the union-bound terms. -/
theorem choose_mul_choose_mul_pow_le' (A B : ℕ) {w k : ℕ} (m : ℕ) (hw : 1 ≤ w) (hk : 1 ≤ k)
    (hB : 0 < B) :
    (A.choose w : ℝ) * (B.choose k * ((k : ℝ) / B) ^ (k + m)) ≤
      (3 * A / w) ^ w * (3 ^ k * ((k : ℝ) / B) ^ m) := by
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have e : (3 * B / k : ℝ) ^ k * ((k : ℝ) / B) ^ (k + m) = 3 ^ k * ((k : ℝ) / B) ^ m := by
    rw [pow_add, ← mul_assoc, ← mul_pow]
    congr 2
    field_simp
  calc (A.choose w : ℝ) * (B.choose k * ((k : ℝ) / B) ^ (k + m))
      ≤ (3 * A / w) ^ w * ((3 * B / k) ^ k * ((k : ℝ) / B) ^ (k + m)) := by
        gcongr
        · exact choose_le_three_mul_div_pow A hw
        · exact choose_le_three_mul_div_pow B hk
    _ = _ := by rw [e]

end Config

/-! ### Good `(16, 32)`-regular expanders exist -/

/-- The expansion radius `t / 10¹⁰` of the `(16, 32)`-regular ensemble on `32 t` bits. -/
def expRad (t : ℕ) : ℕ := t / 10 ^ 10

theorem expRad_mul_le (t : ℕ) : 10 ^ 10 * expRad t ≤ t := by
  unfold expRad; rw [mul_comm]; exact Nat.div_mul_le_self t _

theorem inner_expBits_le {t w : ℕ} (hw : 1 ≤ w) (hwt : 10 ^ 10 * w ≤ t) :
    (3 * ((32 * t : ℕ) : ℝ) / w) * (3 ^ 14 * (((14 * w : ℕ) : ℝ) / ((16 * t : ℕ) : ℝ)) ^ 2) ≤
      1 / 8 := by
  have hw0 : (0 : ℝ) < w := by exact_mod_cast hw
  have ht0 : (0 : ℝ) < t := by
    have : 1 ≤ t := by omega
    exact_mod_cast this
  have hwt' : (10 ^ 10 : ℝ) * w ≤ t := by exact_mod_cast hwt
  push_cast
  have e : 3 * (32 * (t : ℝ)) / w * (3 ^ 14 * (14 * w / (16 * t)) ^ 2) =
      (3 * 32 * 3 ^ 14 * 196 / 256) * (w / t) := by
    field_simp; ring
  rw [e, mul_div_assoc', div_le_div_iff₀ ht0 (by norm_num)]
  nlinarith

theorem inner_expChecks_le {t w : ℕ} (hw : 1 ≤ w) (hwt : 10 ^ 10 * w ≤ t) :
    (3 * ((16 * t : ℕ) : ℝ) / w) * (3 ^ 28 * (((28 * w : ℕ) : ℝ) / ((32 * t : ℕ) : ℝ)) ^ 4) ≤
      1 / 8 := by
  have hw0 : (0 : ℝ) < w := by exact_mod_cast hw
  have ht0 : (0 : ℝ) < t := by
    have : 1 ≤ t := by omega
    exact_mod_cast this
  have hwt' : (10 ^ 10 : ℝ) * w ≤ t := by exact_mod_cast hwt
  push_cast
  have e : 3 * (16 * (t : ℝ)) / w * (3 ^ 28 * (28 * w / (32 * t)) ^ 4) =
      (3 * 16 * 3 ^ 28 * 28 ^ 4 / 32 ^ 4) * (w ^ 3 / t ^ 3) := by
    field_simp
  rw [e, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
  have h3 : ((10 ^ 10 : ℝ) * w) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (by positivity) hwt' 3
  rw [mul_pow] at h3
  nlinarith [pow_pos hw0 3]

/-- **Most `(16, 32)`-regular configurations expand on the bit side.** -/
theorem card_badExpansion_bits_le {t : ℕ} (ht : 1 ≤ t) :
    (#{σ : Fin (32 * t) × Fin 16 ≃ Fin (16 * t) × Fin 32 | ∃ S : Finset (Fin (32 * t)),
        1 ≤ #S ∧ #S ≤ expRad t ∧
        #(((S ×ˢ (univ : Finset (Fin 16))).map σ.toEmbedding).image Prod.fst) ≤ 14 * #S} : ℝ) ≤
      (16 * t * 32).factorial / 7 := by
  have hcard : Fintype.card (Fin (32 * t)) * 16 = Fintype.card (Fin (16 * t)) * 32 := by
    simp only [Fintype.card_fin]; ring
  have hR := expRad_mul_le t
  set n := (16 * t * 32).factorial
  refine (card_badExpansion_le hcard (expRad t) 14 (by simp only [Fintype.card_fin]; omega)
    (by simp only [Fintype.card_fin]; omega) (by simp only [Fintype.card_fin]; omega)
    (by norm_num)).trans ?_
  simp only [Fintype.card_fin]
  have hterm : ∀ w ∈ Icc 1 (expRad t), ((32 * t).choose w : ℝ) * (n * ((16 * t).choose (14 * w) *
      (((14 * w : ℕ) : ℝ) / ((16 * t : ℕ) : ℝ)) ^ (w * 16))) ≤ n * (1 / 8) ^ w := by
    intro w hw
    rw [mem_Icc] at hw
    have hwt : 10 ^ 10 * w ≤ t := (Nat.mul_le_mul_left _ hw.2).trans hR
    have hb := choose_mul_choose_mul_pow_le' (32 * t) (16 * t) (2 * w) hw.1 (k := 14 * w)
      (by omega) (by omega)
    have hin := inner_expBits_le hw.1 hwt
    have he : w * 16 = 14 * w + 2 * w := by ring
    have hpow : (3 * ((32 * t : ℕ) : ℝ) / w) ^ w * (3 ^ (14 * w) *
        (((14 * w : ℕ) : ℝ) / ((16 * t : ℕ) : ℝ)) ^ (2 * w)) ≤ (1 / 8) ^ w := by
      set a : ℝ := (((14 * w : ℕ) : ℝ) / ((16 * t : ℕ) : ℝ))
      rw [pow_mul, pow_mul, ← mul_pow, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hin w
    calc ((32 * t).choose w : ℝ) * (n * ((16 * t).choose (14 * w) *
          (((14 * w : ℕ) : ℝ) / ((16 * t : ℕ) : ℝ)) ^ (w * 16)))
        = n * (((32 * t).choose w : ℝ) * ((16 * t).choose (14 * w) *
          (((14 * w : ℕ) : ℝ) / ((16 * t : ℕ) : ℝ)) ^ (14 * w + 2 * w))) := by rw [he]; ring
      _ ≤ n * (1 / 8) ^ w := by gcongr; exact hb.trans hpow
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum]
  have := geom_eighth_le (expRad t)
  calc (n : ℝ) * ∑ w ∈ Icc 1 (expRad t), (1 / 8 : ℝ) ^ w ≤ n * (1 / 7) := by gcongr
    _ = n / 7 := by ring

/-- **Most `(32, 16)`-regular configurations expand**: the transposed ensemble. -/
theorem card_badExpansion_checks_le {t : ℕ} (ht : 1 ≤ t) :
    (#{τ : Fin (16 * t) × Fin 32 ≃ Fin (32 * t) × Fin 16 | ∃ S : Finset (Fin (16 * t)),
        1 ≤ #S ∧ #S ≤ expRad t ∧
        #(((S ×ˢ (univ : Finset (Fin 32))).map τ.toEmbedding).image Prod.fst) ≤ 28 * #S} : ℝ) ≤
      (32 * t * 16).factorial / 7 := by
  have hcard : Fintype.card (Fin (16 * t)) * 32 = Fintype.card (Fin (32 * t)) * 16 := by
    simp only [Fintype.card_fin]; ring
  have hR := expRad_mul_le t
  set n := (32 * t * 16).factorial
  refine (card_badExpansion_le hcard (expRad t) 28 (by simp only [Fintype.card_fin]; omega)
    (by simp only [Fintype.card_fin]; omega) (by simp only [Fintype.card_fin]; omega)
    (by norm_num)).trans ?_
  simp only [Fintype.card_fin]
  have hterm : ∀ w ∈ Icc 1 (expRad t), ((16 * t).choose w : ℝ) * (n * ((32 * t).choose (28 * w) *
      (((28 * w : ℕ) : ℝ) / ((32 * t : ℕ) : ℝ)) ^ (w * 32))) ≤ n * (1 / 8) ^ w := by
    intro w hw
    rw [mem_Icc] at hw
    have hwt : 10 ^ 10 * w ≤ t := (Nat.mul_le_mul_left _ hw.2).trans hR
    have hb := choose_mul_choose_mul_pow_le' (16 * t) (32 * t) (4 * w) hw.1 (k := 28 * w)
      (by omega) (by omega)
    have hin := inner_expChecks_le hw.1 hwt
    have he : w * 32 = 28 * w + 4 * w := by ring
    have hpow : (3 * ((16 * t : ℕ) : ℝ) / w) ^ w * (3 ^ (28 * w) *
        (((28 * w : ℕ) : ℝ) / ((32 * t : ℕ) : ℝ)) ^ (4 * w)) ≤ (1 / 8) ^ w := by
      set a : ℝ := (((28 * w : ℕ) : ℝ) / ((32 * t : ℕ) : ℝ))
      rw [pow_mul, pow_mul, ← mul_pow, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hin w
    calc ((16 * t).choose w : ℝ) * (n * ((32 * t).choose (28 * w) *
          (((28 * w : ℕ) : ℝ) / ((32 * t : ℕ) : ℝ)) ^ (w * 32)))
        = n * (((16 * t).choose w : ℝ) * ((32 * t).choose (28 * w) *
          (((28 * w : ℕ) : ℝ) / ((32 * t : ℕ) : ℝ)) ^ (28 * w + 4 * w))) := by rw [he]; ring
      _ ≤ n * (1 / 8) ^ w := by gcongr; exact hb.trans hpow
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum]
  have := geom_eighth_le (expRad t)
  calc (n : ℝ) * ∑ w ∈ Icc 1 (expRad t), (1 / 8 : ℝ) ^ w ≤ n * (1 / 7) := by gcongr
    _ = n / 7 := by ring

/-- **Good `(16, 32)`-regular expanders exist.** For every `t ≥ 1` there is a configuration on
`32 t` bits and `16 t` checks whose Tanner graph is a `3/4`-expander on sets of at most
`t / 10¹⁰` bits, and whose transposed graph is a `3/4`-expander on sets of at most `t / 10¹⁰`
checks. -/
theorem exists_expanding_config {t : ℕ} (ht : 1 ≤ t) :
    ∃ σ : Fin (32 * t) × Fin 16 ≃ Fin (16 * t) × Fin 32,
      (∀ S : Finset (Fin (32 * t)), S.Nonempty → #S ≤ expRad t →
        3 * 16 * #S < 4 * #(ExpanderCode.nbr (ldpcCheck σ) S)) ∧
      (∀ S : Finset (Fin (16 * t)), S.Nonempty → #S ≤ expRad t →
        3 * 32 * #S < 4 * #(ExpanderCode.nbr (ldpcCheck σ)ᵀ S)) := by
  set Bad1 : Finset (Fin (32 * t) × Fin 16 ≃ Fin (16 * t) × Fin 32) :=
    {σ | ∃ S : Finset (Fin (32 * t)), 1 ≤ #S ∧ #S ≤ expRad t ∧
      #(((S ×ˢ (univ : Finset (Fin 16))).map σ.toEmbedding).image Prod.fst) ≤ 14 * #S}
  set Bad2 : Finset (Fin (32 * t) × Fin 16 ≃ Fin (16 * t) × Fin 32) :=
    {σ | ∃ S : Finset (Fin (16 * t)), 1 ≤ #S ∧ #S ≤ expRad t ∧
      #(((S ×ˢ (univ : Finset (Fin 32))).map σ.symm.toEmbedding).image Prod.fst) ≤ 28 * #S}
  have h2 : #Bad2 = #{τ : Fin (16 * t) × Fin 32 ≃ Fin (32 * t) × Fin 16 |
      ∃ S : Finset (Fin (16 * t)), 1 ≤ #S ∧ #S ≤ expRad t ∧
        #(((S ×ˢ (univ : Finset (Fin 32))).map τ.toEmbedding).image Prod.fst) ≤ 28 * #S} :=
    card_equiv (Equiv.symmEquiv _ _) fun σ => by
      simp only [Bad2, mem_filter, mem_univ, true_and]
      exact Iff.rfl
  have hb1 := card_badExpansion_bits_le ht
  have hb2 := card_badExpansion_checks_le ht
  rw [← h2] at hb2
  have htot : #(univ : Finset (Fin (32 * t) × Fin 16 ≃ Fin (16 * t) × Fin 32)) =
      (16 * t * 32).factorial := by
    rw [card_univ, Fintype.card_equiv (Fintype.equivOfCardEq (by
      simp only [Fintype.card_prod, Fintype.card_fin]; ring))]
    simp only [Fintype.card_prod, Fintype.card_fin]
    congr 1; ring
  have he : (32 * t * 16).factorial = (16 * t * 32).factorial := by congr 1; ring
  rw [he] at hb2
  have hpos : (0 : ℝ) < (16 * t * 32).factorial := by exact_mod_cast Nat.factorial_pos _
  obtain ⟨σ, -, hσ⟩ : ∃ σ ∈ (univ : Finset (Fin (32 * t) × Fin 16 ≃ Fin (16 * t) × Fin 32)),
      σ ∉ Bad1 ∪ Bad2 := by
    by_contra hall
    push Not at hall
    have hle := (card_le_card hall).trans (card_union_le _ _)
    rw [htot] at hle
    have hle' : ((16 * t * 32).factorial : ℝ) ≤ #Bad1 + #Bad2 := by exact_mod_cast hle
    linarith
  rw [mem_union, not_or] at hσ
  refine ⟨σ, fun S hS hSt => ?_, fun S hS hSt => ?_⟩
  · have hS1 : 1 ≤ #S := card_pos.2 hS
    have hD : ¬ #(((S ×ˢ (univ : Finset (Fin 16))).map σ.toEmbedding).image Prod.fst) ≤
        14 * #S := fun h => hσ.1 (mem_filter.2 ⟨mem_univ _, S, hS1, hSt, h⟩)
    have := two_mul_card_image_le σ S
    omega
  · have hS1 : 1 ≤ #S := card_pos.2 hS
    have hD : ¬ #(((S ×ˢ (univ : Finset (Fin 32))).map σ.symm.toEmbedding).image Prod.fst) ≤
        28 * #S := fun h => hσ.2 (mem_filter.2 ⟨mem_univ _, S, hS1, hSt, h⟩)
    have := two_mul_card_image_le σ.symm S
    rw [← ldpcCheck_transpose] at this
    omega

end LinearCode

namespace ExpanderCode

open LinearCode

/-- Column weights bound the column degrees. -/
theorem colDeg_le_of_colWeightLe {κ ι : Type*} [Fintype κ] {H : Matrix κ ι F2} {c : ℕ}
    (h : H.ColWeightLe c) (j : ι) : colDeg H j ≤ c := h j

/-- **Random LDPC codes are decodable by bit flipping** (Sipser–Spielman, unconditionally). For
every `t ≥ 1` there is a `(16, 32)`-regular check matrix `H` on `32 t` bits and `16 t` checks such
that bit flipping corrects every error of weight at most `t / (2 ⋅ 10¹⁰)` on the code `ker H`, and
also on the code `ker Hᵀ`; both codes have distance more than `t / 10¹⁰`. -/
theorem exists_flipDecodable_ldpc {t : ℕ} (ht : 1 ≤ t) :
    ∃ H : Matrix (Fin (16 * t)) (Fin (32 * t)) F2, H.ColWeightLe 16 ∧ H.RowWeightLe 32 ∧
      (∀ x ∈ LinearCode.ofCheck H, ∀ e, 2 * hammingNorm e ≤ expRad t → flipDecode H (x + e) = x) ∧
      (∀ x ∈ LinearCode.ofCheck Hᵀ, ∀ e, 2 * hammingNorm e ≤ expRad t →
        flipDecode Hᵀ (x + e) = x) ∧
      ((expRad t + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist
        (LinearCode.ofCheck H : Set (Fin (32 * t) → F2)) ∧
      ((expRad t + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist
        (LinearCode.ofCheck Hᵀ : Set (Fin (16 * t) → F2)) := by
  obtain ⟨σ, h1, h2⟩ := exists_expanding_config ht
  have hc1 := ldpcCheck_colWeightLe σ
  have hc2 : (ldpcCheck σ)ᵀ.ColWeightLe 32 := by
    rw [ldpcCheck_transpose]; exact ldpcCheck_colWeightLe σ.symm
  refine ⟨ldpcCheck σ, hc1, ldpcCheck_rowWeightLe σ,
    fun x hx e he => flipDecode_add _ (colDeg_le_of_colWeightLe hc1) h1 hx he,
    fun x hx e he => flipDecode_add _ (colDeg_le_of_colWeightLe hc2) h2 hx he,
    natCast_le_minDist_of_expansion _ (colDeg_le_of_colWeightLe hc1) h1,
    natCast_le_minDist_of_expansion _ (colDeg_le_of_colWeightLe hc2) h2⟩

end ExpanderCode
