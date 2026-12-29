/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ErrorPeriods
import FTQCLean.Stabilizer.LogicalDistance
import FTQCLean.Symplectic.InformationSites
import FTQCLean.Symplectic.PauliVolume

/-!
# A packing bound for hidden syndrome dimensions

If a radius-`e` error space loses `r` independent checks, each
syndrome on its largest seed has `2^r` distinct lifts within the
original ball. If the seed protects `t` pairs against weight `2*e`,
all radius-`e` errors on some `t` whole sites have distinct syndromes.
Both factors must fit inside the physical Pauli ball.
-/

open Symp Module Finset

namespace StabCode

variable {ι α : Type*} [Fintype ι] {e m : ℕ}

/-- Any family of distinct syndromes on the enlarged seed lifts
to a full coset of periods per member, inside the same radius. -/
theorem period_packing (S : StabCode ι) (p : α → Symp ι F2)
    (hw : ∀ i, weight (p i) ≤ e)
    (hi : ∀ i j, p i - p j ∈ S.errorPeriods {P | P.weight ≤ e} → i = j) :
    2 ^ (S.rank - (S.errorSeed {P | P.weight ≤ e}).rank) * Nat.card α ≤
      hammingBallCard 4 (Fintype.card ι) e := by
  let D : Set (Pauli ι) := {P | P.weight ≤ e}
  let V := S.errorPeriods D
  let U := dual S.hat
  obtain ⟨W, hd, hs⟩ := IsModularLattice.exists_disjoint_and_sup_eq
    (S.dual_hat_le_errorPeriods D)
  have hw' : W ≤ V := le_sup_right.trans_eq hs
  have hu : U ≤ V := S.dual_hat_le_errorPeriods D
  have hdim : finrank F2 W = S.rank - (S.errorSeed D).rank := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (dual S.hat) W
    rw [hd.eq_bot, finrank_bot, hs] at h
    have h₁ := finrank_add_finrank_dual S.hat
    have h₂ := finrank_add_finrank_dual (S.errorPeriods D)
    rw [rank, rank, hat_errorSeed]
    omega
  let Y := {v : Symp ι F2 // weight v ≤ e}
  have he (a : W × α) : ∃ q : Y, p a.2 + a.1.val - q.val ∈ U := by
    obtain ⟨q, hq, h⟩ := mem_errorPeriods_weight_iff.1 (hw' a.1.property) _ (hw a.2)
    exact ⟨⟨q, hq⟩, h⟩
  choose f hf using he
  have hinj : Function.Injective f := by
    rintro ⟨u, i⟩ ⟨v, j⟩ heq
    have h := U.sub_mem (hf (u, i)) (hf (v, j))
    rw [heq, sub_sub_sub_cancel_right] at h
    change p i + u.val - (p j + v.val) ∈ U at h
    rw [add_sub_add_comm] at h
    have hu' := W.sub_mem u.property v.property
    have h' := V.sub_mem (hu h) (hw' hu')
    rw [add_sub_cancel_right] at h'
    obtain rfl := hi i j h'
    rw [sub_self, zero_add] at h
    have huv := Submodule.disjoint_def.1 hd _ h hu'
    exact Prod.ext (Subtype.ext (sub_eq_zero.1 huv)) rfl
  have hcard := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_prod, Module.natCard_eq_pow_finrank (K := F2), Nat.card_zmod, hdim] at hcard
  rw [← card_weight_le]
  exact hcard

/-- On some set of `distanceQubits m` sites, distinct errors up to
half the test weight are distinguishable, without a purity hypothesis. -/
theorem exists_distinguishable_sites (S : StabCode ι) (hm : 2 * e ≤ m) :
    ∃ A : Finset ι, #A = S.distanceQubits m ∧
      ∀ p ∈ supported (A : Set ι), ∀ q ∈ supported (A : Set ι),
        weight p ≤ e → weight q ≤ e → p - q ∈ dual S.hat → p = q := by
  obtain ⟨A, ha, hd⟩ := exists_information_sites (S.protectedPaulis m)
  refine ⟨A, ha, fun p hp q hq h₁ h₂ hn => sub_eq_zero.1 ?_⟩
  have hw : weight (p - q) ≤ m := by
    rw [sub_eq_add_neg]
    apply (weight_add_le _ _).trans
    rw [weight_neg]
    omega
  rw [← Submodule.mem_bot (R := F2), ← hd, protectedPaulis, dual_dual]
  refine ⟨le_sup_right (b := S.shortNormalizer m) ?_,
    (supported (A : Set ι) : Submodule F2 (Symp ι F2)).sub_mem hp hq⟩
  obtain ⟨P, he⟩ := GenPauli.toSymp_surjective (φ := F2.toPhase) (p - q)
  exact Submodule.subset_span ⟨P, mem_normalizer_iff_toSymp.2 (he.symm ▸ hn),
    by rwa [GenPauli.weight_def, he], he⟩

/-- **Period and protection tradeoff.** The volume factor is the
full quaternary ball on the protected number of qubits. -/
theorem period_mul_protected_ball_le (S : StabCode ι) (hm : 2 * e ≤ m) :
    let T := S.errorSeed {P | P.weight ≤ e}
    2 ^ (S.rank - T.rank) * hammingBallCard 4 (T.distanceQubits m) e ≤
      hammingBallCard 4 (Fintype.card ι) e := by
  intro T
  obtain ⟨A, ha, h⟩ := T.exists_distinguishable_sites hm
  let X := {p : (supported (A : Set ι) : Submodule F2 (Symp ι F2)) // weight p.val ≤ e}
  rw [← ha, ← card_weight_le_supported]
  refine S.period_packing (fun p : X => p.val.val) (fun p => p.property) ?_
  intro p q hpq
  refine Subtype.ext (Subtype.ext (h _ p.val.property _ q.val.property p.property q.property ?_))
  rwa [show T = _ from rfl, hat_errorSeed, dual_dual]

end StabCode
