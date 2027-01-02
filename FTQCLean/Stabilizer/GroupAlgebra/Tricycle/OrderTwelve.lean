/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.GroupAlgebra.Tricycle.OrderTwelve.UnitCase

/-!
# `d_Z ≤ d_X` for tricycle codes on abelian groups of order at most fifteen

Menon et al., *Magic tricycles*, arXiv:2508.10714v2, Thm. `thm::dzdx`. The new case is
`ℤ₂ × ℤ₂ × ℤ₃`. Orthogonal idempotents give `𝔽₂[V₄ × ℤ₃] ≅ 𝔽₂[V₄] × 𝔽₄[V₄]`, with
`V₄ = ℤ₂ × ℤ₂`. Principality then becomes linear algebra on the augmentation ideals modulo the
socle.

The proof distinguishes three cases.

* The `𝔽₄[V₄]` projection is non-principal: there is a `Z`-logical of weight at most four.
* The `𝔽₂[V₄]` projection is non-principal and two `𝔽₄[V₄]` components are non-units: again
  `d_Z ≤ 4`.
* Two `𝔽₄[V₄]` components are units: a case analysis on `d_X`.

The main result is `Tricycle.zDistance_le_xDistance_of_card_le_fifteen`.
-/

open Finset Matrix

namespace Tricycle

/-! ### Part 7: `d_Z ≤ d_X` for every finite abelian group of order `≤ 15` -/

section SmallOrderFifteen

private noncomputable def addEquivV4Z3OfOrderTwelve {G : Type*} [AddCommGroup G] [Fintype G]
    (hcard : Fintype.card G = 12) {e1 e2 y : G}
    (he1 : e1 + e1 = 0) (he2 : e2 + e2 = 0) (he10 : e1 ≠ 0) (he20 : e2 ≠ 0) (he12 : e1 ≠ e2)
    (hy3 : (3 : ℕ) • y = 0) (hy0 : y ≠ 0) :
    V4Z3 ≃+ G := by
  have h2ns : ∀ (a : ZMod 2) (e : G), e + e = 0 →
      (a + a).val • e = 0 := fun a e _ => by
    have haa : a + a = 0 := by revert a; decide
    rw [haa]; simp
  have hadd2 : ∀ (a b : ZMod 2) (e : G), e + e = 0 →
      (a + b).val • e = a.val • e + b.val • e := fun a b e he => by
    have hc : a = 0 ∨ a = 1 := by revert a; decide
    have hd : b = 0 ∨ b = 1 := by revert b; decide
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
    · simp
    · simp
    · simp
    · change ((1 : ZMod 2) + 1).val • e = (1 : ℕ) • e + (1 : ℕ) • e
      rw [show (1 : ZMod 2) + 1 = 0 by decide, one_nsmul, he]; simp
  have hadd3 : ∀ (a b : ZMod 3), (a + b).val • y = a.val • y + b.val • y := fun a b => by
    rcases ZMod.eq_zero_or_one_or_two a with rfl | rfl | rfl <;>
      rcases ZMod.eq_zero_or_one_or_two b with rfl | rfl | rfl
    · simp
    · simp
    · simp
    · simp
    · change ((1 : ZMod 3) + 1).val • y = (1 : ℕ) • y + (1 : ℕ) • y
      rw [show (1 : ZMod 3) + 1 = 2 by decide, show (2 : ZMod 3).val = 2 by decide, two_nsmul,
        one_nsmul]
    · change ((1 : ZMod 3) + 2).val • y = (1 : ℕ) • y + (2 : ℕ) • y
      rw [show (1 : ZMod 3) + 2 = 0 by decide, ← add_nsmul, hy3]; simp
    · simp
    · change ((2 : ZMod 3) + 1).val • y = (2 : ℕ) • y + (1 : ℕ) • y
      rw [show (2 : ZMod 3) + 1 = 0 by decide, ← add_nsmul, hy3]; simp
    · change ((2 : ZMod 3) + 2).val • y = (2 : ℕ) • y + (2 : ℕ) • y
      rw [show (2 : ZMod 3) + 2 = 1 by decide, show (1 : ZMod 3).val = 1 by decide, ← add_nsmul]
      calc (1 : ℕ) • y = (1 : ℕ) • y + (3 : ℕ) • y := by rw [hy3, add_zero]
        _ = (2 + 2 : ℕ) • y := by rw [← add_nsmul]
  let f : V4Z3 →+ G :=
    { toFun := fun ⟨⟨a, b⟩, c⟩ => a.val • e1 + b.val • e2 + c.val • y
      map_zero' := by simp
      map_add' := fun ⟨⟨a1, b1⟩, c1⟩ ⟨⟨a2, b2⟩, c2⟩ => by
        change (a1 + a2).val • e1 + (b1 + b2).val • e2 + (c1 + c2).val • y =
          (a1.val • e1 + b1.val • e2 + c1.val • y) + (a2.val • e1 + b2.val • e2 + c2.val • y)
        rw [hadd2 a1 a2 e1 he1, hadd2 b1 b2 e2 he2, hadd3 c1 c2]; abel }
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨⟨a, b⟩, c⟩ h
    change a.val • e1 + b.val • e2 + c.val • y = 0 at h
    -- Double h to kill e1 and e2!
    have h2y : (c.val + c.val) • y = 0 := by
      have hdouble : (a.val • e1 + b.val • e2 + c.val • y) +
          (a.val • e1 + b.val • e2 + c.val • y) = 0 := by rw [h, add_zero]
      have ha2 : a.val • e1 + a.val • e1 = 0 := by
        rw [← smul_add, he1, smul_zero]
      have hb2 : b.val • e2 + b.val • e2 = 0 := by
        rw [← smul_add, he2, smul_zero]
      calc (c.val + c.val) • y = c.val • y + c.val • y := add_nsmul _ _ _
        _ = (a.val • e1 + a.val • e1) + (b.val • e2 + b.val • e2) + (c.val • y + c.val • y) := by
            rw [ha2, hb2, zero_add, zero_add]
        _ = (a.val • e1 + b.val • e2 + c.val • y) + (a.val • e1 + b.val • e2 + c.val • y) := by
            abel
        _ = 0 := hdouble
    have hc0 : c = 0 := by
      rcases ZMod.eq_zero_or_one_or_two c with rfl | rfl | rfl
      · rfl
      · exfalso
        have h2y' : (2 : ℕ) • y = 0 := by
          simpa only [show (1 : ZMod 3).val = 1 by decide] using h2y
        apply hy0
        calc y = (1 : ℕ) • y + (2 : ℕ) • y := by rw [h2y', add_zero, one_nsmul]
          _ = (3 : ℕ) • y := by rw [← add_nsmul]
          _ = 0 := hy3
      · exfalso
        have h4y : (4 : ℕ) • y = 0 := by
          simpa only [show (2 : ZMod 3).val = 2 by decide] using h2y
        apply hy0
        calc y = (1 : ℕ) • y + (3 : ℕ) • y := by rw [hy3, add_zero, one_nsmul]
          _ = (4 : ℕ) • y := by rw [← add_nsmul]
          _ = 0 := h4y
    subst hc0
    simp only [ZMod.val_zero, zero_smul, add_zero] at h
    have ha_c : a = 0 ∨ a = 1 := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) a
    have hb_c : b = 0 ∨ b = 1 := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) b
    rcases ha_c with rfl | rfl <;> rcases hb_c with rfl | rfl
    · rfl
    · exfalso; simp only [ZMod.val_zero, zero_smul, zero_add,
        show (1 : ZMod 2).val = 1 by decide, one_nsmul] at h; exact he20 h
    · exfalso; simp only [ZMod.val_zero, zero_smul, add_zero,
        show (1 : ZMod 2).val = 1 by decide, one_nsmul] at h; exact he10 h
    · exfalso; simp only [show (1 : ZMod 2).val = 1 by decide, one_nsmul] at h
      apply he12
      grind
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, by rw [hcard]; decide⟩
  exact AddEquiv.ofBijective f hbij

/-- Menon et al. (arXiv:2508.10714v2), Thm. `thm::dzdx`, for every finite abelian group of order
at most fifteen: `d_Z ≤ d_X`. -/
theorem zDistance_le_xDistance_of_card_le_fifteen {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (hcard : Fintype.card G ≤ 15) (a b c : G → F2) :
    (groupCode a b c).zDistance ≤ (groupCode a b c).xDistance := by
  by_cases h11 : Fintype.card G ≤ 11
  · exact zDistance_le_xDistance_of_card_le_eleven h11 a b c
  by_cases h2 : Fintype.card {g : G // g + g = 0} ≤ 2
  · exact zDistance_le_xDistance_of_twoTorsion_le_two h2 a b c
  · -- `|G[2]| > 2` forces `|G| = 12` and `|G[2]| = 4`.
    let T : AddSubgroup G :=
      { carrier := {g : G | g + g = 0}
        zero_mem' := add_zero 0
        add_mem' := fun {x y} hx hy => by
          change (x + y) + (x + y) = 0
          calc (x + y) + (x + y) = (x + x) + (y + y) := by abel
            _ = 0 := by rw [hx, hy, add_zero]
        neg_mem' := fun {x} hx => by
          change (-x) + (-x) = 0
          calc (-x) + (-x) = -(x + x) := by abel
            _ = 0 := by rw [hx, neg_zero] }
    let sm : F2 → T → T := fun r x => if r = 0 then 0 else x
    let : Module F2 T :=
      { smul := sm
        one_smul := fun x => by change sm 1 x = x; simp [sm]
        mul_smul := fun r s x => by
          change sm (r * s) x = sm r (sm s x)
          rcases F2.eq_zero_or_eq_one r with rfl | rfl <;>
            rcases F2.eq_zero_or_eq_one s with rfl | rfl
            <;>
            simp [sm]
        smul_zero := fun r => by
          change sm r 0 = 0
          rcases F2.eq_zero_or_eq_one r with rfl | rfl <;> simp [sm]
        smul_add := fun r x y => by
          change sm r (x + y) = sm r x + sm r y
          rcases F2.eq_zero_or_eq_one r with rfl | rfl <;> simp [sm]
        add_smul := fun r s x => by
          change sm (r + s) x = sm r x + sm s x
          rcases F2.eq_zero_or_eq_one r with rfl | rfl <;>
            rcases F2.eq_zero_or_eq_one s with rfl | rfl
          · simp [sm]
          · simp [sm]
          · simp [sm]
          · simp only [F2.add_self, sm, ↓reduceIte, one_ne_zero]
            exact Subtype.ext x.property.symm
        zero_smul := fun x => by change sm 0 x = 0; simp [sm] }
    have hcardT_pow : Fintype.card T = 2 ^ Module.finrank F2 T := by
      have eB := (Module.finBasis F2 T).equivFun
      rw [Fintype.card_congr eB.toEquiv, Fintype.card_fun, Fintype.card_fin,
        show Fintype.card F2 = 2 by decide]
    have hdvd : Fintype.card T ∣ Fintype.card G :=
      ⟨T.index, by
        rw [mul_comm, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
        exact T.index_mul_card.symm⟩
    have hcardT_eq : Fintype.card T = Fintype.card {g : G // g + g = 0} := rfl
    have hdim_ge2 : 2 ≤ Module.finrank F2 T := by
      by_contra hlt
      have hle2 : 2 ^ Module.finrank F2 T ≤ 2 := by
        calc 2 ^ Module.finrank F2 T ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) (by omega)
          _ = 2 := by norm_num
      omega
    have h4dvdT : 4 ∣ Fintype.card T := by
      rw [hcardT_pow]
      exact ⟨2 ^ (Module.finrank F2 T - 2), by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, Nat.add_sub_of_le hdim_ge2]⟩
    have h4dvdG : 4 ∣ Fintype.card G := dvd_trans h4dvdT hdvd
    have hcardG12 : Fintype.card G = 12 := by
      obtain ⟨k, hk⟩ := h4dvdG
      omega
    have hcardT4 : Fintype.card T = 4 := by
      have hle : Fintype.card T ≤ 12 := by rw [← hcardG12]; exact Nat.le_of_dvd (by omega) hdvd
      have hlt4 : Module.finrank F2 T < 3 := by
        by_contra hge3
        have h8dvdT : 8 ∣ Fintype.card T := by
          rw [hcardT_pow]
          exact ⟨2 ^ (Module.finrank F2 T - 3), by
            rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add, Nat.add_sub_of_le (by omega)]⟩
        have h8dvdG : 8 ∣ 12 := hcardG12 ▸ dvd_trans h8dvdT hdvd
        exact (by decide : ¬ (8 ∣ 12)) h8dvdG
      have hdim2 : Module.finrank F2 T = 2 := by omega
      rw [hcardT_pow, hdim2]; norm_num
    -- Pick two distinct nonzero elements e1, e2 ∈ T!
    have hex_e1 : ∃ e1 : T, e1 ≠ 0 := by
      have hnt : Nontrivial T := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
      exact exists_ne (0 : T)
    obtain ⟨e1, he1_ne⟩ := hex_e1
    have hex_e2 : ∃ e2 : T, e2 ≠ 0 ∧ e2 ≠ e1 := by
      let S2 : Finset T := {0, e1}
      have hcardS2 : S2.card ≤ 2 := Finset.card_le_two
      have hne : (Finset.univ \ S2).Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty]
        intro hemp
        have hsub : (Finset.univ : Finset T) ⊆ S2 := Finset.sdiff_eq_empty_iff_subset.1 hemp
        have := Finset.card_le_card hsub
        rw [Finset.card_univ, hcardT4] at this
        omega
      obtain ⟨e2, he2⟩ := hne
      have he2' := (Finset.mem_sdiff.1 he2).2
      simp only [S2, Finset.mem_insert, Finset.mem_singleton, not_or] at he2'
      exact ⟨e2, he2'.1, he2'.2⟩
    obtain ⟨e2, he2_ne, he12_ne⟩ := hex_e2
    -- By Cauchy's theorem (3 ∣ |G| = 12), pick y : G of additive order 3!
    have h3dvd : 3 ∣ Fintype.card G := by rw [hcardG12]; decide
    let : Fact (Nat.Prime 3) := ⟨by decide⟩
    obtain ⟨y, hy_ord⟩ := exists_prime_addOrderOf_dvd_card 3 h3dvd
    have hy3 : (3 : ℕ) • y = 0 := by rw [← hy_ord]; exact addOrderOf_nsmul_eq_zero y
    have hy0 : y ≠ 0 := fun h => by
      rw [h, addOrderOf_zero] at hy_ord; exact (by decide : (1 : ℕ) ≠ 3) hy_ord
    let e : V4Z3 ≃+ G := addEquivV4Z3OfOrderTwelve hcardG12 e1.property e2.property
      (fun h => he1_ne (Subtype.ext h)) (fun h => he2_ne (Subtype.ext h))
      (fun h => he12_ne (Subtype.ext h.symm)) hy3 hy0
    exact zDistance_le_xDistance_of_addEquiv e a b c
      (zDistance_le_xDistance_v4z3 (a ∘ e) (b ∘ e) (c ∘ e))

/-- For every finite abelian group `G` of order at most `15`, the overall code distance of every
tricycle code on `G` equals `d_Z`. -/
theorem distance_toStabCode_eq_zDistance_of_card_le_fifteen {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] (hcard : Fintype.card G ≤ 15) (a b c : G → F2) :
    (groupCode a b c).toStabCode.distance = (groupCode a b c).zDistance := by
  rw [CSSCode.distance_toStabCode,
    min_eq_right (zDistance_le_xDistance_of_card_le_fifteen hcard a b c)]

/-- Any hypothetical abelian tricycle counterexample to `d_Z ≤ d_X` must have group order at
least `16` (`16 ≤ |G|`), pushing the smallest possible open order from `12` to `16`. -/
theorem sixteen_le_card_of_xDistance_lt_zDistance {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {a b c : G → F2}
    (hlt : (groupCode a b c).xDistance < (groupCode a b c).zDistance) :
    16 ≤ Fintype.card G := by
  by_contra hlt16
  exact not_lt_of_ge (zDistance_le_xDistance_of_card_le_fifteen (by omega) a b c) hlt

end SmallOrderFifteen

end Tricycle
