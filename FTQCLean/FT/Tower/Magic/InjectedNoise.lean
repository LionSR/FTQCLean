/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.Protocol.DecodingNoise
import FTQCLean.FT.Tower.Magic.InjectedOutput

/-!
# The noise of the Steane tower with injected magic states

`STower.InjCircuit.tower_out` says at which places the output of the tower can have a fault or an
error: the locations that fail (`InjCircuit.fail`), and the outputs with a fault next to them
(`InjCircuit.hit`). This file describes both by families of sets of physical locations, and bounds
the masses of these families.

## Main statements

* `InjCircuit.lift`, `InjCircuit.exists_lift`: if a set of locations of the circuit fails, the
  faults of the tower contain a set of the lifted family.
* `InjCircuit.mass_lift_le`: the weight of the lifted family is at most that of the family itself,
  for rates that are doubly exponentially small in the number of levels, except at the input. The
  rate at the input is not suppressed (`MInj.ωRate_le`), because an injection encoder is not fault
  tolerant.
* `InjCircuit.wit`, `InjCircuit.exists_wit_of_hit`: the same for a fault next to an output.
* `InjCircuit.mass_wit_le`: the weight is at most `1644 p`, for any number of levels.
* `InjCircuit.wit_subset`: these faults are in the region of the output. The regions of different
  outputs are disjoint.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 13.2, Procedure 14.1 and Theorem 14.6; *Fault-Tolerant Quantum Computation
with Constant Overhead*, `arXiv:1310.2984v3`, Section 5. The constants are not from the sources.
-/

open Finset

namespace STower

open CSSTower HTower ATower MTower MInj OutCircuit OutCircuit.Flags DecodingNoise

namespace InjCircuit

variable {R I J : Type} [Fintype R] {rJ : J → ℕ} [DecidableEq R] [Fintype I] [DecidableEq I]

/-- The faults of the encoders and of the simulation, among those of the next level. -/
def emb (X : InjCircuit R I rJ) : (R × Fin 18) ⊕ (sft X.fix).L → X.next.C.L :=
  (Sum.map id Sum.inl : _ → (R × Fin 18) ⊕ (dft X.fix X.o).L)

theorem emb_injective (X : InjCircuit R I rJ) : Function.Injective X.emb :=
  Function.Injective.sumMap (fun _ _ h => h) Sum.inl_injective

/-- **The malignant sets of a location** in the next level. -/
noncomputable def mal (X : InjCircuit R I rJ) (l : X.C.L) : Finset (Finset X.next.C.L) :=
  (malS X.fix X.wl l).image fun M => M.image X.emb

theorem exists_wit (X : InjCircuit R I rJ) (Φ : Finset X.next.C.L) :
    ∃ g : X.C.L → Finset X.next.C.L, (∀ l ∈ X.bad Φ, g l ∈ X.mal l ∧ g l ⊆ Φ) ∧
      ∀ l ∈ X.bad Φ, ∀ l' ∈ X.bad Φ, l ≠ l' → Disjoint (g l) (g l') := by
  obtain ⟨g, h1, h2⟩ := exists_wit_phiS X.fix X.wl (X.low Φ)
  refine ⟨fun l => (g l).image X.emb, fun l hl => ⟨mem_image_of_mem _ (h1 l hl).1,
    image_subset_iff.2 fun s hs => mem_low.1 ((h1 l hl).2 hs)⟩, fun l hl l' hl' hne =>
      (disjoint_image X.emb_injective).2 (h2 l hl l' hl' hne)⟩

theorem exists_graft (X : InjCircuit R I rJ) {Φ : Finset X.next.C.L} {M : Finset X.C.L}
    (hM : M ⊆ X.bad Φ) : ∃ N ∈ graft X.mal M, N ⊆ Φ := by
  obtain ⟨g, h1, h2⟩ := X.exists_wit Φ
  exact ⟨M.biUnion g, mem_graft (fun l hl => (h1 l (hM hl)).1) fun l hl l' hl' =>
    h2 l (hM hl) l' (hM hl'), biUnion_subset.2 fun l hl => (h1 l (hM hl)).2⟩

/-- **The sets of faults of the level `k` that can make all locations of a set of `W` fail.** -/
noncomputable def lift (X : InjCircuit R I rJ) (W : Finset (Finset X.C.L)) :
    ∀ k, Finset (Finset (X.tower k).C.L)
  | 0 => W
  | k + 1 => (X.lift W k).biUnion (graft (X.tower k).mal)

theorem exists_lift (X : InjCircuit R I rJ) {W : Finset (Finset X.C.L)} {M : Finset X.C.L}
    (hM : M ∈ W) (k : ℕ) : ∀ {Φ : Finset (X.tower k).C.L}, M ⊆ X.fail k Φ →
      ∃ N ∈ X.lift W k, N ⊆ Φ := by
  induction k with
  | zero => exact fun h => ⟨M, hM, h⟩
  | succ k ih =>
    intro Φ h
    obtain ⟨N, hN, h1⟩ := ih (Φ := (X.tower k).bad Φ) h
    obtain ⟨N', hN', h2⟩ := (X.tower k).exists_graft h1
    exact ⟨N', mem_biUnion.2 ⟨N, hN, hN'⟩, h2⟩

omit [Fintype R] [DecidableEq R] [Fintype I] [DecidableEq I] in
theorem wl_injective (X : InjCircuit R I rJ) : Function.Injective X.wl := fun r r' h => by
  obtain ⟨A, B, h1, -⟩ := X.first r
  obtain ⟨A', B', h2, -⟩ := X.first r'
  have m1 : (X.wl r, Op.wait (X.ι r)) ∈ X.C.prog := by rw [h1]; simp
  have m2 : (X.wl r', Op.wait (X.ι r')) ∈ X.C.prog := by rw [h2]; simp
  have h3 := List.inj_on_of_nodup_map X.C.nodup m1 m2 h
  exact X.inj (by injection (Prod.ext_iff.1 h3).2)

/-- **The rates after one level**: `327645 c²`, and `327645 c² + 17 c + ω` at the input. -/
theorem mass_mal_le (X : InjCircuit R I rJ) {p : X.next.C.L → ℝ} {c ω : ℝ} (h0 : ∀ l, 0 ≤ p l)
    (hc : ∀ l, (∀ r, l ≠ X.next.wl r) → p l ≤ c) (hω : ∀ r, p (X.next.wl r) ≤ ω) :
    (∀ l, (∀ r, l ≠ X.wl r) → familyWeight p (X.mal l) ≤ 327645 * c ^ 2) ∧
      ∀ r, familyWeight p (X.mal (X.wl r)) ≤ 327645 * c ^ 2 + 17 * c + ω := by
  have h1 : ∀ s, (p ∘ X.emb) (Sum.inr s) ≤ c := fun s => hc _ fun r h => Sum.inr_ne_inl h
  have h2 : ∀ (r : R) (m : Fin 18), m ≠ 0 → (p ∘ X.emb) (Sum.inl (r, m)) ≤ c := fun r m hm =>
    hc _ fun r' h => hm (congrArg Prod.snd (Sum.inl_injective h))
  have hle : ∀ l, familyWeight p (X.mal l) ≤ 327645 * c ^ 2 +
      ∑ _r ∈ univ.filter (fun r => X.wl r = l), (17 * c + ω) := fun l =>
    (familyWeight_image_comp X.emb_injective p _).trans_le
      (sum_malS_le X.fix X.wl (fun l => h0 _) h1 h2 hω l)
  refine ⟨fun l hl => (hle l).trans ?_, fun r => (hle _).trans ?_⟩
  · rw [filter_eq_empty_iff.2 fun r _ h => hl r h.symm, sum_empty, add_zero]
  · have : univ.filter (fun r' => X.wl r' = X.wl r) = {r} := by
      ext r'
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun h => X.wl_injective h, fun h => h ▸ rfl⟩
    rw [this, sum_singleton]
    linarith

/-- **The weight of the lifted sets**, for rates at most `c`, and `ω` at the input. -/
theorem mass_lift_le (X : InjCircuit R I rJ) (W : Finset (Finset X.C.L)) (k : ℕ) :
    ∀ {p : (X.tower k).C.L → ℝ} {c ω : ℝ}, (∀ l, 0 ≤ p l) → 0 ≤ c →
      (∀ l, (∀ r, l ≠ (X.tower k).wl r) → p l ≤ c) → (∀ r, p ((X.tower k).wl r) ≤ ω) →
      ∃ q : X.C.L → ℝ, (∀ l, 0 ≤ q l) ∧ (∀ l, (∀ r, l ≠ X.wl r) → q l ≤ cRate k c) ∧
        (∀ r, q (X.wl r) ≤ ωRate k c ω) ∧ familyWeight p (X.lift W k) ≤ familyWeight q W := by
  induction k with
  | zero => exact fun {p _ _} h0 _ h1 h2 => ⟨p, h0, h1, h2, le_rfl⟩
  | succ k ih =>
    intro p c ω h0 hc0 hc hω
    obtain ⟨q, h1, h2, h3, h4⟩ := ih (p := fun l => familyWeight p ((X.tower k).mal l))
      (c := 327645 * c ^ 2) (ω := 327645 * c ^ 2 + 17 * c + ω) (fun l => familyWeight_nonneg h0 _)
      (by positivity) ((X.tower k).mass_mal_le h0 hc hω).1 ((X.tower k).mass_mal_le h0 hc hω).2
    exact ⟨q, h1, h2, h3, ((familyWeight_biUnion_le h0 _ _).trans (sum_le_sum fun M _ =>
      familyWeight_graft_le h0 _ M)).trans h4⟩

/-! ### Faults next to an output -/

/-- The malignant pairs of a location without input. -/
noncomputable def malP (X : InjCircuit R I rJ) (l : X.C.L) : Finset (Finset X.next.C.L) :=
  ((rectS X.fix l).powersetCard 2).image fun M => M.image (X.emb ∘ Sum.inr)

theorem mal_eq_malP (X : InjCircuit R I rJ) {l : X.C.L} (hl : ∀ r, X.wl r ≠ l) :
    X.mal l = X.malP l := by
  unfold mal malS malP
  rw [filter_eq_empty_iff.2 fun r _ => hl r, biUnion_empty, union_empty, image_image]
  refine image_congr fun M _ => ?_
  simp only [Function.comp_apply, map_eq_image, image_image]
  rfl

/-- **The sets of faults that can make an error on the output `i`.** -/
noncomputable def wit (X : InjCircuit R I rJ) (i : I) : ∀ k, Finset (Finset (X.tower k).C.L)
  | 0 => ∅
  | k + 1 => ((X.tower k).near i).image (fun l => {l}) ∪
      (X.wit i k).biUnion (graft (X.tower k).malP)

/-- These sets contain no first location on a qubit of the input. -/
theorem wit_ne (X : InjCircuit R I rJ) (i : I) (k : ℕ) :
    ∀ M ∈ X.wit i k, ∀ s ∈ M, ∀ r, (X.tower k).wl r ≠ s := by
  cases k with
  | zero => exact fun M hM => absurd hM (notMem_empty M)
  | succ k =>
    intro M hM s hs r h
    rcases mem_union.1 hM with hM | hM
    · obtain ⟨l, hl, rfl⟩ := mem_image.1 hM
      rw [mem_singleton.1 hs] at h
      rcases mem_union.1 hl with hl | hl
      · obtain ⟨t, -, ht⟩ := mem_image.1 hl
        exact Sum.inr_ne_inl (ht.trans h.symm)
      · obtain ⟨t, -, ht⟩ := mem_image.1 hl
        exact Sum.inr_ne_inl (ht.trans h.symm)
    · obtain ⟨N, -, hM⟩ := mem_biUnion.1 hM
      obtain ⟨l, -, N', hN', hs⟩ := exists_of_mem_graft hM hs
      obtain ⟨T, -, rfl⟩ := mem_image.1 hN'
      obtain ⟨t, -, ht⟩ := mem_image.1 hs
      exact Sum.inr_ne_inl (ht.trans h.symm)

/-- **If some level has a fault next to the output `i`, the faults contain a set of `wit i`.** -/
theorem exists_wit_of_hit (X : InjCircuit R I rJ) (i : I) (k : ℕ) :
    ∀ {Φ : Finset (X.tower k).C.L}, X.hit i k Φ → ∃ M ∈ X.wit i k, M ⊆ Φ := by
  induction k with
  | zero => exact fun h => h.elim
  | succ k ih =>
    intro Φ h
    rcases h with h | h
    · obtain ⟨l, h1, h2⟩ := not_disjoint_iff.1 h
      exact ⟨{l}, mem_union_left _ (mem_image_of_mem _ h1), singleton_subset_iff.2 h2⟩
    · obtain ⟨M, hM, h1⟩ := ih h
      obtain ⟨g, h2, h3⟩ := (X.tower k).exists_wit Φ
      exact ⟨M.biUnion g, mem_union_right _ (mem_biUnion.2 ⟨M, hM, mem_graft (fun l hl =>
        (X.tower k).mal_eq_malP (X.wit_ne i k M hM l hl) ▸ (h2 l (h1 hl)).1)
          fun l hl l' hl' => h3 l (h1 hl) l' (h1 hl')⟩),
        biUnion_subset.2 fun l hl => (h2 l (h1 hl)).2⟩

theorem card_near_le (X : InjCircuit R I rJ) (i : I) : #(X.near i) ≤ 822 :=
  (card_union_le _ _).trans (add_le_add (card_image_le.trans
    (card_exRec_le X.fix.toHCircuit.toCircuit _ _)) (card_image_le.trans
      (card_fin 12).le))

theorem mass_malP_le (X : InjCircuit R I rJ) {p : ℝ} (l : X.C.L) :
    familyWeight (fun _ => p) (X.malP l) ≤ 327645 * p ^ 2 := by
  have h : Function.Injective (X.emb ∘ Sum.inr) := X.emb_injective.comp Sum.inr_injective
  refine (familyWeight_image h p _).trans_le ?_
  refine (sum_le_card_nsmul _ _ (p ^ 2) fun M hM => ?_).trans ?_
  · rw [prod_const, (mem_powersetCard.1 hM).2]
  · rw [nsmul_eq_mul, card_powersetCard]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg p)
    refine (Nat.cast_le.2 (Nat.choose_le_choose 2
      (card_exRec_le X.fix.toHCircuit.toCircuit l _))).trans (le_of_eq ?_)
    norm_num [Nat.choose_two_right]

/-- **The weight of the faults next to an output** is linear in `p`, for any number of levels. -/
theorem mass_wit_le (X : InjCircuit R I rJ) (i : I) (k : ℕ) : ∀ {p : ℝ}, 0 ≤ p →
    327645 * p ≤ 1 / 2 → familyWeight (fun _ => p) (X.wit i k) ≤ 1644 * p := by
  induction k with
  | zero => exact fun hp _ => sum_empty.trans_le (by positivity)
  | succ k ih =>
    intro p hp h1
    have h2 : 327645 * p ^ 2 ≤ p / 2 := by nlinarith
    have h3 := (familyWeight_graft_const hp (X.tower k).mass_malP_le (X.wit i k)).trans
      (ih (by positivity) (by nlinarith))
    have h4 : familyWeight (fun _ => p) (((X.tower k).near i).image fun l => {l}) ≤ 822 * p := by
      refine (sum_image_le_of_nonneg fun _ _ => prod_nonneg fun _ _ => hp).trans ?_
      simp only [prod_singleton, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (X.tower k).card_near_le i) hp
    refine (familyWeight_union_le (fun _ => hp) _ _).trans ((add_le_add h4 h3).trans ?_)
    linarith

/-- A location of the extended rectangle of a location of the region of an output is in its region
at the next level. -/
theorem rect_subset (X : InjCircuit R I rJ) {i : I} {l : X.C.L} (hl : l ∈ X.regs.reg i) :
    ∀ s ∈ rectS X.fix l, X.emb (Sum.inr s) ∈ X.next.regs.reg i := fun s hs =>
  ⟨Sum.inl s, ((X.regs.fixT X.regT X.notMem_regT).closed i).exRec_subset X.fix.nodup hl
    (X.fix.complete l) _ s hs, rfl⟩

/-- **The faults that can make an error on an output are in its region.** -/
theorem wit_subset (X : InjCircuit R I rJ) (i : I) (k : ℕ) :
    ∀ M ∈ X.wit i k, ∀ s ∈ M, s ∈ (X.tower k).regs.reg i := by
  induction k with
  | zero => intro M hM; exact absurd hM (notMem_empty M)
  | succ k ih =>
    intro M hM s hs
    rcases mem_union.1 hM with hM | hM
    · obtain ⟨l, hl, rfl⟩ := mem_image.1 hM
      rw [mem_singleton.1 hs]
      rcases mem_union.1 hl with h | h
      · obtain ⟨t, ht, rfl⟩ := mem_image.1 h
        exact (X.tower k).rect_subset ((X.tower k).regs.last_mem i) t ht
      · obtain ⟨n, -, rfl⟩ := mem_image.1 h
        exact ⟨Sum.inr (i, n), (rfl : i = i), rfl⟩
    · obtain ⟨N, hN, hM⟩ := mem_biUnion.1 hM
      obtain ⟨l, hl, N', hN', hs⟩ := exists_of_mem_graft hM hs
      obtain ⟨T, hT, rfl⟩ := mem_image.1 hN'
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hs
      exact (X.tower k).rect_subset (ih N hN l hl) t ((mem_powersetCard.1 hT).1 ht)

end InjCircuit

end STower
