/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.SemanticMalignant

/-!
# Counting the semantic malignant pairs of the Steane exRecs, and the semantic tower

`FTQCLean.FT.Tower.SemanticMalignant` builds a level reduction of the CSS Steane tower whose bad
locations and malignant pairs are decided by the faults that can actually act on one of the two
Pauli-frame pictures (`CSSTower.SemMal.levelReductionSemQ`). This file counts the malignant pairs
with a certificate checked by kernel `decide`, and proves the threshold theorem with the improved
count at every level of the quantum tower, with no hypothesis on the levels.

## The certificate and the count

* Every half of a Steane EC gadget has 21 preparations, 14 comparison measurements and 7
  syndrome measurements; each is a tape site in exactly one picture. Per EC gadget (180 labels),
  `42` labels are effective only in the X picture (`CSSTower.SemMal.xoLab`), `42` only in the Z
  picture (`CSSTower.SemMal.zoLab`), and `96` in both (`CSSTower.SemMal.card_xoLab`,
  `CSSTower.SemMal.card_zoLab`, by kernel `decide`, for both orders of the halves).
* A pair of an X-only and a Z-only EC site is not malignant; neither is a pair with an idle site,
  nor a pair inside one trailing EC. For a `CNOT` with two input and two output links (the worst
  case) the exRec has `4 * 180 + 7` sites that are not idle, of which `168` are X-only and `168`
  Z-only, and the count is
  `C(727, 2) - 168 * 168 - 2 * (C(180, 2) - 42 * 42) = 263901 - 28224 - 28692 = 206985`
  (`CSSTower.SemMal.card_semPairs_le`), against `231681` pairs without idle sites,
  `295425` refined pairs and `C(810, 2) = 327645` pairs of Definition 14.4.

## Main statements

* `CSSTower.SemMal.card_semPairs_le`: at most `206985` semantic malignant pairs per location.
* `CSSTower.SemMal.towerQ_levelReduces_sem`: every level reduces the rate `q` to `206985 q ^ 2`.
* `CSSTower.SemMal.towerQ_born_statDist_le_sem` (**Theorem 14.7 with semantic malignant pairs,
  Born rule, no hypothesis on the levels**): for `0 ≤ p ≤ 1 / 206985`, the level `l` of the
  quantum tower is within `T (206985 p) ^ (2 ^ l) / 206985` of the ideal Born-rule outcome
  distribution of `C`.
* `CSSTower.SemMal.towerQ_born_toleratesRate_sem` (Theorem 10.4, `p < 1 / 206985`),
  `CSSTower.SemMal.towerQ_born_toleratesRate_of_lt_fixedThreshold_sem` (the threshold of
  eq. (14.61) for `M_2 = 206985`), `CSSTower.SemMal.towerQ_born_exists_level_card_le_pow_nine_sem`
  (the overhead `450 x ^ 9 T`).
* **Benign sets cause no logical fault** (`CSSTower.SemMal.exists_sim_benign`): with Pauli faults
  confined to `Φ`, the simulated circuit has no fault at any location none of whose semantic
  malignant pairs lies in `Φ`. In particular (`CSSTower.SemMal.benign_pair`) one fault on an
  X-only site and one on a Z-only site of the same EC gadget, whatever the Paulis, give exactly
  the ideal outcome distribution, although the consumer of the link is bad for Definition 14.4;
  an instance on the Bell circuit is `CSSTower.SemMal.bell_benign_pair`.

## Restrictions

As in `FTQCLean.FT.Tower.SemanticMalignant`: CSS circuits, Pauli faults not depending on the
tape, and a malignant family certified by the inert components (every pair outside it is benign),
not the exact family of Definition 14.7.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 14.4 and 14.7, Theorems 10.4, 14.6 and 14.7, eq. (14.61).
-/

open Finset

namespace CSSTower

namespace SemMal

/-! ### The certificate: labels effective in one picture only -/

section Labels

/-- **The labels of an EC gadget effective only in the X picture**: its preparations and
measurements of basis `false` (`|0⟩`, `Z` measurements), the order of the halves being `o`. -/
def xoLab (o : Bool) : Finset (Bool × HLoc) :=
  univ.filter fun a => hPM a.2 = true ∧ hBasis (o + a.1 + 1) (o + a.1) a.2 = false

/-- **The labels of an EC gadget effective only in the Z picture**: its preparations and
measurements of basis `true` (`|+⟩`, `X` measurements). -/
def zoLab (o : Bool) : Finset (Bool × HLoc) :=
  univ.filter fun a => hPM a.2 = true ∧ hBasis (o + a.1 + 1) (o + a.1) a.2 = true

/-- **42 labels of every EC gadget are effective only in the X picture** (kernel `decide`). -/
theorem card_xoLab (o : Bool) : #(xoLab o) = 42 := by
  cases o <;> decide

/-- **42 labels of every EC gadget are effective only in the Z picture** (kernel `decide`). -/
theorem card_zoLab (o : Bool) : #(zoLab o) = 42 := by
  cases o <;> decide

/-- The other 96 labels of an EC gadget (its `CNOT`s) are effective in both pictures. -/
theorem card_not_hPM : #(univ.filter fun a : Bool × HLoc => hPM a.2 = false) = 96 := by
  decide

theorem disjoint_xoLab_zoLab (o : Bool) : Disjoint (xoLab o) (zoLab o) := by
  refine disjoint_left.mpr fun a ha hb => ?_
  have h1 := (mem_filter.mp ha).2.2
  have h2 := (mem_filter.mp hb).2.2
  rw [h1] at h2
  exact Bool.noConfusion h2

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}

theorem eff_idle {βp : Site P → Bool} {s : Site P} (h : STower.IdleSite P s) :
    eff P βp s = false := by
  have : ¬ eff P βp s = true := fun he => eff_eq_true.mp he (Or.inr h)
  simpa using this

theorem eff_ec_false {βp : Site P → Bool} {k : Lnk P} {a : Bool × HLoc}
    (h1 : hPM a.2 = true) (h2 : βp (DagExRec.Site.ec k a) = true) :
    eff P βp (DagExRec.Site.ec k a) = false := by
  have : ¬ eff P βp (DagExRec.Site.ec k a) = true := fun he => by
    refine eff_eq_true.mp he (Or.inl ?_)
    obtain ⟨h, g⟩ := a
    exact ⟨h1, h2⟩
  simpa using this

theorem ftBasis_ec (β : L → Bool) (o : Bool) (k : Lnk P) (a : Bool × HLoc) :
    ftBasis P β o (DagExRec.Site.ec k a) = hBasis (o + a.1 + 1) (o + a.1) a.2 := rfl

/-- An X-only EC site is inert in the Z picture. -/
theorem effZ_xo (β : L → Bool) (o : Bool) (k : Lnk P) {a : Bool × HLoc} (ha : a ∈ xoLab o) :
    eff P (ftBasis P (fun l => !β l) (!o)) (DagExRec.Site.ec k a) = false := by
  obtain ⟨h1, h2⟩ := (mem_filter.mp ha).2
  refine eff_ec_false h1 ?_
  rw [ftBasis_dual, ftBasis_ec, h2]
  rfl

/-- A Z-only EC site is inert in the X picture. -/
theorem effX_zo (β : L → Bool) (o : Bool) (k : Lnk P) {a : Bool × HLoc} (ha : a ∈ zoLab o) :
    eff P (ftBasis P β o) (DagExRec.Site.ec k a) = false :=
  eff_ec_false (mem_filter.mp ha).2.1 (mem_filter.mp ha).2.2

/-- An X-only EC site is effective in the X picture. -/
theorem effX_xo (β : L → Bool) (o : Bool) (k : Lnk P) {a : Bool × HLoc} (ha : a ∈ xoLab o) :
    eff P (ftBasis P β o) (DagExRec.Site.ec k a) = true := by
  refine eff_eq_true.mpr fun hi => ?_
  rcases hi with ht | hi
  · obtain ⟨h, g⟩ := a
    have h2 := (mem_filter.mp ha).2.2
    have := ht.2
    change hBasis (o + h + 1) (o + h) g = true at this
    rw [show hBasis (o + h + 1) (o + h) g = false from h2] at this
    exact Bool.noConfusion this
  · exact STower.not_idleSite_ec k a hi

/-- A Z-only EC site is effective in the Z picture. -/
theorem effZ_zo (β : L → Bool) (o : Bool) (k : Lnk P) {a : Bool × HLoc} (ha : a ∈ zoLab o) :
    eff P (ftBasis P (fun l => !β l) (!o)) (DagExRec.Site.ec k a) = true := by
  refine eff_eq_true.mpr fun hi => ?_
  rcases hi with ht | hi
  · obtain ⟨h, g⟩ := a
    have h2 := (mem_filter.mp ha).2.2
    have := ht.2
    rw [ftBasis_dual] at this
    change (!hBasis (o + h + 1) (o + h) g) = true at this
    rw [show hBasis (o + h + 1) (o + h) g = true from h2] at this
    exact Bool.noConfusion this
  · exact STower.not_idleSite_ec k a hi

end Labels

/-! ### The count -/

section Count

variable {Out : Type}

/-- The arithmetic of the semantic count. For a `CNOT` (`r = 7` sites of its gadget are not
idle, `a, b ≤ 2` links in and out) the maximum is at `a = b = 2`; a one-qubit exRec has at most
`C(450, 2) = 101025` pairs. -/
theorem sem_arith {x e n a b r : ℕ}
    (h : x + 16110 * b + 42 * n * (42 * n) ≤ e.choose 2 + 1764 * b) (he : e ≤ 180 * n + r)
    (hn : n ≤ a + b) (hk : (r = 7 ∧ a ≤ 2 ∧ b ≤ 2) ∨ (r ≤ 90 ∧ a ≤ 1 ∧ b ≤ 1)) :
    x ≤ 206985 := by
  rcases hk with ⟨rfl, ha, hb⟩ | ⟨hr, ha, hb⟩
  · have hC := Nat.choose_le_choose 2 he
    generalize e.choose 2 = c at h hC
    have hn4 : n ≤ 4 := by omega
    interval_cases b <;> interval_cases n <;> norm_num [Nat.choose_two_right] at hC <;> omega
  · have h450 : 180 * n + r ≤ 450 := by omega
    have h2 : e.choose 2 ≤ (450 : ℕ).choose 2 :=
      Nat.choose_le_choose 2 (he.trans h450)
    have h3 : (450 : ℕ).choose 2 = 101025 := by norm_num [Nat.choose_two_right]
    have h4 : 1764 * b ≤ 16110 * b := by omega
    omega

set_option linter.longDeclaration false in
/-- **The semantic count**: a location has at most `206985` semantic malignant pairs. The worst
case is a `CNOT` with two input and two output links: `727` sites of its exRec are not idle, the
`168 * 168` pairs of an X-only and a Z-only EC site are benign, and so are the pairs inside one
of the two trailing ECs (`C(180, 2) - 42 * 42` each, beyond the benign ones). -/
theorem card_semPairs_le (o : Bool) (D : Circuit Out) (j : D.L) :
    #(semPairs o D j) ≤ 206985 := by
  classical
  obtain ⟨⟨j', op⟩, hj, hjj⟩ := List.mem_map.mp (D.complete j)
  simp only at hjj
  subst hjj
  set W := wir D.nodup
  set E := W.exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc) j' fun _ => false
  set E' := E.filter fun s => ¬ STower.IdleSite D.prog s
  set Kin := univ.filter fun k : Lnk D.prog => W.cons k = j'
  set Kout := univ.filter fun k : Lnk D.prog => W.prod k = j'
  set K : Finset (Lnk D.prog) := univ.filter fun k => W.cons k = j' ∨ W.prod k = j'
  let ecE : Lnk D.prog → (Bool × HLoc) ↪ Site D.prog := fun k =>
    ⟨fun a => DagExRec.Site.ec k a, fun _ _ h => (DagExRec.Site.ec_injective2 h).2⟩
  set XO := K.biUnion fun k => (xoLab o).map (ecE k)
  set ZO := K.biUnion fun k => (zoLab o).map (ecE k)
  let pr : Site D.prog × Site D.prog → Finset (Site D.prog) := fun p => {p.1, p.2}
  set XZ := (XO ×ˢ ZO).image pr
  set R := Kout.biUnion fun k => (ecSites k).powersetCard 2
  set A := E'.powersetCard 2 \ R
  -- the EC sites of the links of `j'` are sites of `E'`
  have hecK : ∀ k ∈ K, ∀ a, (DagExRec.Site.ec k a : Site D.prog) ∈ E' := by
    intro k hk a
    refine mem_filter.mpr ⟨W.mem_exRec.mpr ((W.inExRec_ec _ _ k a).mpr ?_),
      STower.not_idleSite_ec k a⟩
    rcases (mem_filter.mp hk).2 with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, rfl⟩
  have hXO : ∀ x ∈ XO, ∃ k ∈ K, ∃ a ∈ xoLab o, x = DagExRec.Site.ec k a := by
    intro x hx
    obtain ⟨k, hk, hx⟩ := mem_biUnion.mp hx
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    exact ⟨k, hk, a, ha, rfl⟩
  have hZO : ∀ x ∈ ZO, ∃ k ∈ K, ∃ a ∈ zoLab o, x = DagExRec.Site.ec k a := by
    intro x hx
    obtain ⟨k, hk, hx⟩ := mem_biUnion.mp hx
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    exact ⟨k, hk, a, ha, rfl⟩
  have hXZd : ∀ x ∈ XO, ∀ z ∈ ZO, x ≠ z := by
    intro x hx z hz he
    obtain ⟨k, -, a, ha, rfl⟩ := hXO x hx
    obtain ⟨k', -, b, hb, rfl⟩ := hZO z hz
    obtain ⟨-, rfl⟩ := DagExRec.Site.ec_injective2 he
    exact disjoint_left.mp (disjoint_xoLab_zoLab o) ha hb
  -- the semantic pairs avoid `R` and `XZ`
  have hsub : semPairs o D j' ⊆ A \ XZ := by
    intro S hS
    obtain ⟨hpw, heff, htr⟩ := mem_semPairs.mp hS
    obtain ⟨hSE, hc⟩ := mem_powersetCard.mp hpw
    have hni : ∀ s ∈ S, ¬ STower.IdleSite D.prog s := by
      intro s hs hi
      rcases heff with h | h
      · have := h s hs
        rw [eff_idle hi] at this
        exact Bool.noConfusion this
      · have := h s hs
        rw [eff_idle hi] at this
        exact Bool.noConfusion this
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_powersetCard.mpr
      ⟨fun s hs => mem_filter.mpr ⟨hSE hs, hni s hs⟩, hc⟩, fun hR => ?_⟩, fun hX => ?_⟩
    · obtain ⟨k, hk, hS'⟩ := mem_biUnion.mp hR
      exact htr k (mem_filter.mp hk).2 (mem_powersetCard.mp hS').1
    · obtain ⟨⟨x, z⟩, hxz, rfl⟩ := mem_image.mp hX
      obtain ⟨hx, hz⟩ := mem_product.mp hxz
      rcases heff with h | h
      · obtain ⟨k, -, b, hb, rfl⟩ := hZO z hz
        have := h (DagExRec.Site.ec k b) (by simp [pr])
        rw [effX_zo D.basis o k hb] at this
        exact Bool.noConfusion this
      · obtain ⟨k, -, a, ha, rfl⟩ := hXO x hx
        have := h (DagExRec.Site.ec k a) (by simp [pr])
        rw [effZ_xo D.basis o k ha] at this
        exact Bool.noConfusion this
  have hR : R ⊆ E'.powersetCard 2 := by
    intro S hS
    obtain ⟨k, hk, hS⟩ := mem_biUnion.mp hS
    obtain ⟨hSk, hc⟩ := mem_powersetCard.mp hS
    refine mem_powersetCard.mpr ⟨fun x hx => ?_, hc⟩
    obtain ⟨a, -, rfl⟩ := mem_map.mp (hSk hx)
    exact hecK k (mem_filter.mpr ⟨mem_univ _, Or.inr (mem_filter.mp hk).2⟩) a
  have hRcard : #R = #Kout * 16110 := by
    rw [card_biUnion]
    · rw [sum_congr rfl fun k _ => by rw [card_powersetCard, card_ecSites], sum_const,
        smul_eq_mul]
      norm_num [Nat.choose_two_right]
    · intro k _ k' _ hne
      refine disjoint_left.mpr fun S hS hS' => ?_
      obtain ⟨hS1, hc⟩ := mem_powersetCard.mp hS
      obtain ⟨x, hx⟩ : S.Nonempty := card_pos.mp (by omega)
      obtain ⟨a, -, ha⟩ := mem_map.mp (hS1 hx)
      obtain ⟨b, -, hb⟩ := mem_map.mp ((mem_powersetCard.mp hS').1 hx)
      exact hne (DagExRec.Site.ec_injective2 (ha.trans hb.symm)).1
  have hXOK : ∀ x ∈ XO, x ∈ E' := by
    intro x hx
    obtain ⟨k, hk, a, -, rfl⟩ := hXO x hx
    exact hecK k hk a
  have hZOK : ∀ x ∈ ZO, x ∈ E' := by
    intro x hx
    obtain ⟨k, hk, a, -, rfl⟩ := hZO x hx
    exact hecK k hk a
  have hXZsub : XZ ⊆ E'.powersetCard 2 := by
    intro T hT
    obtain ⟨⟨x, z⟩, hxz, rfl⟩ := mem_image.mp hT
    obtain ⟨hx, hz⟩ := mem_product.mp hxz
    refine mem_powersetCard.mpr ⟨fun y hy => ?_, card_pair (hXZd x hx z hz)⟩
    rcases mem_insert.mp hy with rfl | hy
    · exact hXOK _ hx
    · rw [mem_singleton.mp hy]
      exact hZOK _ hz
  have hcardXO : #XO = #K * 42 := by
    rw [card_biUnion]
    · rw [sum_congr rfl fun k _ => by rw [card_map, card_xoLab], sum_const, smul_eq_mul]
    · intro k _ k' _ hne
      refine disjoint_left.mpr fun x hx hx' => ?_
      obtain ⟨a, -, rfl⟩ := mem_map.mp hx
      obtain ⟨b, -, hb⟩ := mem_map.mp hx'
      exact hne (DagExRec.Site.ec_injective2 hb).1.symm
  have hcardZO : #ZO = #K * 42 := by
    rw [card_biUnion]
    · rw [sum_congr rfl fun k _ => by rw [card_map, card_zoLab], sum_const, smul_eq_mul]
    · intro k _ k' _ hne
      refine disjoint_left.mpr fun x hx hx' => ?_
      obtain ⟨a, -, rfl⟩ := mem_map.mp hx
      obtain ⟨b, -, hb⟩ := mem_map.mp hx'
      exact hne (DagExRec.Site.ec_injective2 hb).1.symm
  have hcardXZ : #XZ = #XO * #ZO := by
    rw [card_image_of_injOn, card_product]
    rintro ⟨x, z⟩ hxz ⟨x', z'⟩ hxz' he
    obtain ⟨hx, hz⟩ := mem_product.mp hxz
    obtain ⟨hx', hz'⟩ := mem_product.mp hxz'
    have e1 : x ∈ ({x', z'} : Finset (Site D.prog)) := by
      change x ∈ pr (x', z')
      rw [← he]
      simp [pr]
    have e2 : z ∈ ({x', z'} : Finset (Site D.prog)) := by
      change z ∈ pr (x', z')
      rw [← he]
      simp [pr]
    rcases mem_insert.mp e1 with h1 | h1
    · rcases mem_insert.mp e2 with h2 | h2
      · exact absurd (h2.trans h1.symm) (hXZd x hx z hz).symm
      · rw [h1, mem_singleton.mp h2]
    · exact absurd (mem_singleton.mp h1) (hXZd x hx z' hz')
  have hXZR : #(XZ ∩ R) ≤ #Kout * 1764 := by
    have hs : XZ ∩ R ⊆ Kout.biUnion fun k =>
        (((xoLab o).map (ecE k)) ×ˢ ((zoLab o).map (ecE k))).image pr := by
      intro T hT
      obtain ⟨hT1, hT2⟩ := mem_inter.mp hT
      obtain ⟨⟨x, z⟩, hxz, rfl⟩ := mem_image.mp hT1
      obtain ⟨hx, hz⟩ := mem_product.mp hxz
      obtain ⟨k, hk, hT2⟩ := mem_biUnion.mp hT2
      have hTk := (mem_powersetCard.mp hT2).1
      refine mem_biUnion.mpr ⟨k, hk, mem_image.mpr ⟨(x, z), mem_product.mpr ⟨?_, ?_⟩, rfl⟩⟩
      · obtain ⟨k', -, a, ha, rfl⟩ := hXO x hx
        obtain ⟨a', -, he⟩ := mem_map.mp
          (hTk (show DagExRec.Site.ec k' a ∈ pr (DagExRec.Site.ec k' a, z) by simp [pr]))
        have he' : (DagExRec.Site.ec k a' : Site D.prog) = DagExRec.Site.ec k' a := he
        obtain ⟨hkk, -⟩ := DagExRec.Site.ec_injective2 he'
        subst hkk
        exact mem_map.mpr ⟨a, ha, rfl⟩
      · obtain ⟨k', -, b, hb, rfl⟩ := hZO z hz
        obtain ⟨b', -, he⟩ := mem_map.mp
          (hTk (show DagExRec.Site.ec k' b ∈ pr (x, DagExRec.Site.ec k' b) by simp [pr]))
        have he' : (DagExRec.Site.ec k b' : Site D.prog) = DagExRec.Site.ec k' b := he
        obtain ⟨hkk, -⟩ := DagExRec.Site.ec_injective2 he'
        subst hkk
        exact mem_map.mpr ⟨b, hb, rfl⟩
    refine (card_le_card hs).trans ((card_biUnion_le).trans ?_)
    calc ∑ k ∈ Kout, #((((xoLab o).map (ecE k)) ×ˢ ((zoLab o).map (ecE k))).image pr)
        ≤ ∑ _k ∈ Kout, 1764 := sum_le_sum fun k _ => (card_image_le).trans (by
          rw [card_product, card_map, card_map, card_xoLab, card_zoLab])
      _ = #Kout * 1764 := by rw [sum_const, smul_eq_mul]
  -- the sites of the exRec that are not idle (as in `STower.card_prunedPairs_le`)
  set U₁ : Finset (Site D.prog) := (K ×ˢ (univ : Finset (Bool × HLoc))).map
    ⟨fun p => DagExRec.Site.ec p.1 p.2, fun p q h => by
      obtain ⟨h1, h2⟩ := DagExRec.Site.ec_injective2 h
      exact Prod.ext h1 h2⟩
  set U₂ : Finset (Site D.prog) :=
    (univ.filter fun g : HLoc => STower.idleLabK op.kind g = false).map
      ⟨DagExRec.Site.gad (Lk := Lnk D.prog) (Le := Bool × HLoc) (Lg := fun _ => HLoc) j',
        DagExRec.Site.gad_injective j'⟩
  have hE' : E' ⊆ U₁ ∪ U₂ := by
    rintro (⟨k, a⟩ | ⟨j'', a⟩) hx <;> obtain ⟨hx, hi⟩ := mem_filter.mp hx <;>
      rw [DagExRec.Wiring.mem_exRec] at hx
    · rw [show (Sum.inl (k, a) : Site D.prog) = DagExRec.Site.ec k a from rfl,
        DagExRec.Wiring.inExRec_ec] at hx
      exact mem_union_left _ (mem_map.mpr ⟨(k, a), mem_product.mpr ⟨mem_filter.mpr
        ⟨mem_univ _, hx.imp_right And.left⟩, mem_univ _⟩, rfl⟩)
    · rw [show (Sum.inr ⟨j'', a⟩ : Site D.prog) = DagExRec.Site.gad j'' a from rfl,
        DagExRec.Wiring.inExRec_gad] at hx
      subst hx
      have ha : STower.idleLabK op.kind a = false := by
        simpa using fun h => hi ((STower.idleSite_gad_iff D.nodup hj a).mpr h)
      exact mem_union_right _ (mem_map.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩, rfl⟩)
  have hKK : #K ≤ #Kin + #Kout := by
    rw [show K = Kin ∪ Kout by ext k; simp [K, Kin, Kout]]
    exact card_union_le _ _
  have hU₁ : #U₁ = #K * 180 := by
    simp [U₁, card_product]
  have hE'c : #E' ≤ 180 * #K +
      #(univ.filter fun g : HLoc => STower.idleLabK op.kind g = false) := by
    refine (card_le_card hE').trans ((card_union_le _ _).trans ?_)
    rw [hU₁, card_map]
    nlinarith
  -- the count
  have h1 : #(semPairs o D j') + #(A ∩ XZ) ≤ #A := by
    have := card_sdiff_add_card_inter A XZ
    have := card_le_card hsub
    omega
  have h2 : #A + #R = #(E'.powersetCard 2) := card_sdiff_add_card_eq_card hR
  have h3 : #XZ ≤ #(A ∩ XZ) + #(XZ ∩ R) := by
    refine (card_le_card fun T hT => ?_).trans (card_union_le _ _)
    by_cases hTR : T ∈ R
    · exact mem_union_right _ (mem_inter.mpr ⟨hT, hTR⟩)
    · exact mem_union_left _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hXZsub hT, hTR⟩, hT⟩)
  have hmain : #(semPairs o D j') + 16110 * #Kout + 42 * #K * (42 * #K) ≤
      (#E').choose 2 + 1764 * #Kout := by
    rw [card_powersetCard] at h2
    rw [hcardXZ, hcardXO, hcardZO] at h3
    have e : #K * 42 * (#K * 42) = 42 * #K * (42 * #K) := by ring
    rw [e] at h3
    omega
  have ha := STower.card_in_le_supp D hj
  have hb := STower.card_out_le_supp D hj
  have hr := STower.card_not_idleLabK op.kind
  cases op with
  | cnot a c h =>
    exact sem_arith hmain (hE'c.trans_eq (by rw [hr]; rfl)) hKK
      (Or.inl ⟨rfl, ha.trans_eq rfl, hb.trans_eq rfl⟩)
  | prep q =>
    exact sem_arith (r := 76) hmain (hE'c.trans_eq (by rw [hr]; rfl)) hKK
      (Or.inr ⟨by norm_num, ha.trans_eq rfl, hb.trans_eq rfl⟩)
  | meas q =>
    exact sem_arith (r := 90) hmain (hE'c.trans_eq (by rw [hr]; rfl)) hKK
      (Or.inr ⟨le_rfl, ha.trans_eq rfl, hb.trans_eq rfl⟩)
  | wait q =>
    exact sem_arith (r := 7) hmain (hE'c.trans_eq (by rw [hr]; rfl)) hKK
      (Or.inr ⟨by norm_num, ha.trans_eq rfl, hb.trans_eq rfl⟩)

end Count

/-! ### The semantic tower -/

section Tower

variable {Out : Type} [Fintype Out] [DecidableEq Out] {I : Type} [Fintype I]

/-- The enumerator of the semantic level reduction is at most `206985 q ^ 2`. -/
theorem enumerator_semQ_le (D : Circuit Out) (hD : PrepFirst ∅ D.prog) (j : D.L) (q : ℝ) :
    (levelReductionSemQ D hD).enumerator j q ≤ 206985 * q ^ 2 := by
  rw [(levelReductionSemQ D hD).enumerator_eq_card_mul (t := 1) fun S hS =>
    card_two_of_mem_semPairs (o := false) (C := fixC D) hS]
  have h : (#((levelReductionSemQ D hD).malignant j) : ℝ) ≤ 206985 := by
    exact_mod_cast card_semPairs_le false (fixC D) j
  have hq : 0 ≤ q ^ 2 := sq_nonneg q
  change (#((levelReductionSemQ D hD).malignant j) : ℝ) * q ^ 2 ≤ _
  gcongr

/-- **Every level of the quantum tower reduces the rate `q` to `206985 q ^ 2`**, with the
semantic bad locations and malignant pairs. -/
theorem towerQ_levelReduces_sem (C : Circuit Out) (hC : PrepFirst ∅ C.prog) (k : ℕ) (q : ℝ) :
    LevelReduces I (noisy (towerQ C (k + 1))) (noisy (towerQ C k)) q (206985 * q ^ 2) :=
  (levelReductionSemQ (towerQ C k) (prepFirst_towerQ C hC k)).levelReduces fun L =>
    enumerator_semQ_le _ _ L q

/-- Theorem 14.7 with the semantic count, in the two-bit semantics. -/
theorem towerQ_statDist_le_sem (C : Circuit Out) (hC : PrepFirst ∅ C.prog) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p ≤ 1 / 206985) (l : ℕ) (ν : AdvNoise (noisy (towerQ C l)) I)
    (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (noisy C).ideal ≤ Fintype.card C.L * ((206985 * p) ^ (2 ^ l) /
        206985) :=
  totalVariationDistance_out_ideal_le_of_levelReduces_sq (Loc := fun k => (towerQ C k).L)
    (fun k => noisy (towerQ C k)) (by norm_num) hp0 hp
    (fun k q _ _ => towerQ_levelReduces_sem C hC k q) l ν hν

/-- **Theorem 14.7 with semantic malignant pairs for quantum CSS circuits and the Steane code,
unconditionally.** Let `C` be a CSS circuit with `T` locations whose `CNOT`s and measurements act
on prepared qubits, and `0 ≤ p ≤ 1 / 206985`. Under every adversarial local stochastic noise of
rate at most `p` (Pauli faults) on the level `l` of the quantum tower of `C`, the Born-rule outcome
distribution is within `T (206985 p) ^ (2 ^ l) / 206985` of the Born-rule outcome distribution of
the ideal circuit `C`. No hypothesis on the levels: every level reduction is
`CSSTower.SemMal.levelReductionSemQ`. -/
theorem towerQ_born_statDist_le_sem (C : Circuit Out) (hC : PrepFirst ∅ C.prog) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p ≤ 1 / 206985) (l : ℕ) (ν : AdvNoise (qnoisy (towerQ C l)) I)
    (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (qnoisy C).ideal ≤ Fintype.card C.L * ((206985 * p) ^ (2 ^ l) /
        206985) := by
  rw [← advNoiseOfQ_out (prepFirst_towerQ C hC l) ν, qnoisy_ideal, C.bornLaw_zero hC]
  exact towerQ_statDist_le_sem C hC hp0 hp l (advNoiseOfQ ν) hν

/-- Theorem 14.7 with the threshold of eq. (14.61) for the semantic count, two-bit semantics. -/
theorem towerQ_toleratesRate_sem (C : Circuit Out) (hC : PrepFirst ∅ C.prog) {p : ℝ}
    (hp0 : 0 < p) (hp : p < MalignantEnumerator.fixedThreshold (pairCountsOf 206985) 1 2) :
    ToleratesRate (Loc := fun k => (towerQ C k).L) I (fun k => noisy (towerQ C k)) p :=
  MalignantEnumerator.toleratesRate_of_lt_fixedThreshold (Loc := fun k => (towerQ C k).L)
    (fun k => noisy (towerQ C k))
    (fun k => levelReductionSemQ (towerQ C k) (prepFirst_towerQ C hC k)) (ι := Unit)
    (fun _ => pairCountsOf 206985) (fun _ => pairCountsOf_nonneg (by norm_num)) (t := 1)
    (A := 2) le_rfl (fun _ _ _ hS => (card_two_of_mem_semPairs hS).ge)
    (fun _ L => ⟨(), fun q _ => by
      rw [poly_pairCountsOf]
      exact enumerator_semQ_le _ _ L q⟩)
    hp0 fun _ => hp

/-- **Theorem 14.7 with the threshold of eq. (14.61) for the semantic count `M_2 = 206985`**, in
the Born-rule semantics: every rate below that threshold is tolerated by the quantum tower. -/
theorem towerQ_born_toleratesRate_of_lt_fixedThreshold_sem (C : Circuit Out)
    (hC : PrepFirst ∅ C.prog) {p : ℝ} (hp0 : 0 < p)
    (hp : p < MalignantEnumerator.fixedThreshold (pairCountsOf 206985) 1 2) :
    ToleratesRate (Loc := fun k => (towerQ C k).L) I (fun k => qnoisy (towerQ C k)) p := by
  have h := towerQ_toleratesRate_sem (I := I) C hC hp0 hp
  intro ε hε
  obtain ⟨l₀, hl₀⟩ := h ε hε
  refine ⟨l₀, fun l hl ν hν => ?_⟩
  have := hl₀ l hl (advNoiseOfQ ν) hν
  rw [advNoiseOfQ_out (prepFirst_towerQ C hC l)] at this
  change totalVariationDistance ν.out (qnoisy C).ideal ≤ ε
  rwa [qnoisy_ideal, C.bornLaw_zero hC]

/-- **The semantic threshold of the quantum tower** (Theorem 10.4, Born rule): every
`0 < p < 1 / 206985` is tolerated, against `1 / 327645` with the pairs of Definition 14.4. -/
theorem towerQ_born_toleratesRate_sem (C : Circuit Out) (hC : PrepFirst ∅ C.prog) {p : ℝ}
    (hp0 : 0 < p) (hp : p < 1 / 206985) :
    ToleratesRate (Loc := fun k => (towerQ C k).L) I (fun k => qnoisy (towerQ C k)) p :=
  towerQ_born_toleratesRate_of_lt_fixedThreshold_sem C hC hp0
    (by rwa [fixedThreshold_pairCountsOf (by norm_num)])

/-- **Theorem 10.4 with its overhead for the semantic tower**: for `0 < p < 1 / 206985` and
`ε > 0`, some level of the quantum tower is `ε`-accurate under every adversarial local stochastic
Pauli noise of rate `p` and has at most `450 x ^ 9 T` locations,
`x = max 1 (log (T / (206985 ε)) / log (1 / (206985 p)))`. -/
theorem towerQ_born_exists_level_card_le_pow_nine_sem (C : Circuit Out)
    (hC : PrepFirst ∅ C.prog) {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 206985) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ l : ℕ, (∀ ν : AdvNoise (qnoisy (towerQ C l)) I, (∀ L, ν.rate L ≤ p) →
        totalVariationDistance ν.out (qnoisy C).ideal ≤ ε) ∧
      (Fintype.card (towerQ C l).L : ℝ) ≤ 450 *
        max 1 (Real.log (Fintype.card C.L / (206985 * ε)) / Real.log (1 / (206985 * p))) ^ 9 *
          Fintype.card C.L := by
  obtain ⟨l, h1, h2⟩ := exists_level_statDist_le_and_card_le_pow_nine
    (Loc := fun k => (towerQ C k).L) (I := I) (fun k => noisy (towerQ C k)) (by norm_num)
    hp0 hp (fun k q _ _ => towerQ_levelReduces_sem C hC k q)
    (fun k => card_ft_le false (fixC (towerQ C k))) hε
  refine ⟨l, fun ν hν => ?_, h2⟩
  have := h1 (advNoiseOfQ ν) hν
  rw [advNoiseOfQ_out (prepFirst_towerQ C hC l)] at this
  change totalVariationDistance ν.out (qnoisy C).ideal ≤ ε
  rwa [qnoisy_ideal, C.bornLaw_zero hC]

end Tower

/-! ### Benign sets cause no logical fault -/

section Benign

variable {Out : Type}

/-- **Benign sets cause no logical fault** (Definition 14.7 and Lemma 14.5): with Pauli faults
confined to `Φ`, the outcome of `FT(C)` is that of `C` with faults `G` that vanish at every
location none of whose semantic malignant pairs lies in `Φ`. -/
theorem exists_sim_benign (o : Bool) (C : Circuit Out) {Φ : Finset (ft o C).L}
    {F : (ft o C).L → Fault} (hF : ∀ s, s ∉ Φ → F s = 0) :
    ∃ G : C.L → Fault, (∀ j, (∀ U ∈ semPairs o C j, ¬ U ⊆ Φ) → G j = 0) ∧
      ∃ h : C.L → Bool, ∀ ω, (ft o C).outcome F ω = C.outcome G (piHom C.prog ω + h) := by
  obtain ⟨G, hG, h, hout⟩ := exists_sim_sem o C hF
  obtain ⟨g, hg, -⟩ := exists_disjoint_witness_sem o C Φ
  exact ⟨G, fun j hj => hG j fun hb => hj (g j) (hg j hb).1 (hg j hb).2, h, hout⟩

/-- An X-only label of the first half of an EC gadget (a syndrome measurement for `o = false`,
a comparison measurement for `o = true`). -/
def xLab (o : Bool) : Bool × HLoc :=
  (false, if o then Sum.inl (Sum.inr (0, true, 0)) else Sum.inr (true, 0))

/-- A Z-only label of the first half of an EC gadget. -/
def zLab (o : Bool) : Bool × HLoc :=
  (false, if o then Sum.inr (true, 0) else Sum.inl (Sum.inr (0, true, 0)))

theorem xLab_mem (o : Bool) : xLab o ∈ xoLab o := by
  cases o <;> decide

theorem zLab_mem (o : Bool) : zLab o ∈ zoLab o := by
  cases o <;> decide

theorem xLab_ne_zLab (o : Bool) : xLab o ≠ zLab o := by
  cases o <;> decide

/-- **A benign pair that Definition 14.4 calls malignant.** Let `x` and `z` be an X-only and a
Z-only site of the EC gadget of a link `k` of `C`. With faults on `x` and `z` only, the consumer
of `k` is bad for Procedure 14.1 with the criterion of Definition 14.4, but no location is
semantically bad, and every realization of `FT(C)` confined to `{x, z}` (any Paulis and record
flips at both sites) has exactly the ideal outcome distribution of `C`. -/
theorem benign_pair [Fintype Out] [DecidableEq Out] (o : Bool) (C : Circuit Out)
    (k : Lnk C.prog) :
    k.cons ∈ badX C.nodup {DagExRec.Site.ec k (xLab o), DagExRec.Site.ec k (zLab o)} ∧
      semBad C.nodup C.basis o {DagExRec.Site.ec k (xLab o), DagExRec.Site.ec k (zLab o)} = ∅ ∧
      ∀ F : (noisy (ft o C)).Real {DagExRec.Site.ec k (xLab o), DagExRec.Site.ec k (zLab o)},
        (noisy (ft o C)).out F = (noisy C).ideal := by
  classical
  set x : Site C.prog := DagExRec.Site.ec k (xLab o)
  set z : Site C.prog := DagExRec.Site.ec k (zLab o)
  set W := wir C.nodup
  have hxz : x ≠ z := fun he => xLab_ne_zLab o (DagExRec.Site.ec_injective2 he).2
  have hbad : k.cons ∈ badX C.nodup {x, z} := by
    refine W.mem_bad_iff.mpr ?_
    have hsub : ({x, z} : Finset (Site C.prog)) ⊆ W.faultsIn {x, z} k.cons
        (W.cutOf 1 {x, z} k.cons) := by
      intro y hy
      refine mem_filter.mpr ⟨hy, ?_⟩
      rcases mem_insert.mp hy with rfl | hy
      · exact (W.inExRec_ec _ _ k _).mpr (Or.inl rfl)
      · rw [mem_singleton.mp hy]
        exact (W.inExRec_ec _ _ k _).mpr (Or.inl rfl)
    have := card_le_card hsub
    rw [card_pair hxz] at this
    exact this
  have hsem : semBad C.nodup C.basis o {x, z} = ∅ := by
    refine eq_empty_of_forall_notMem fun j hj => ?_
    obtain ⟨g, hg, -⟩ := exists_disjoint_witness_sem o C {x, z}
    obtain ⟨hmem, hsub⟩ := hg j hj
    have hgj : g j = {x, z} :=
      eq_of_subset_of_card_le hsub (by rw [card_pair hxz, card_two_of_mem_semPairs hmem])
    obtain ⟨-, heff, -⟩ := mem_semPairs.mp hmem
    rw [hgj] at heff
    rcases heff with h | h
    · have := h z (by simp)
      rw [effX_zo C.basis o k (zLab_mem o)] at this
      exact Bool.noConfusion this
    · have := h x (by simp)
      rw [effZ_xo C.basis o k (xLab_mem o)] at this
      exact Bool.noConfusion this
  refine ⟨hbad, hsem, fun F => ?_⟩
  obtain ⟨r', hr'⟩ := (levelReductionSem o C).sim F
  rw [← hr']
  have h0 : r'.val = 0 := funext fun l => r'.property l (by
    change l ∉ semBad C.nodup C.basis o {x, z}
    rw [hsem]
    exact notMem_empty l)
  change lawOf (C.outcome r'.val) = lawOf (C.outcome 0)
  rw [h0]

/-- The link of the Bell circuit from the preparation of `|+⟩` to the `CNOT`. -/
def bellLink : Lnk bell.prog :=
  ⟨(0, 0), by decide⟩

theorem bellLink_cons : bellLink.cons = 2 := by
  decide

/-- **The benign pair on the Bell circuit**: one fault on an X-only site and one on a Z-only site
of the EC gadget between the preparation of `|+⟩` and the `CNOT` make the `CNOT` bad for
Definition 14.4, yet `FT(bell)` keeps exactly the ideal outcome distribution (`(0, 0)` and
`(1, 1)` with probability `1 / 2`). -/
theorem bell_benign_pair :
    (2 : Fin 5) ∈ badX bell.nodup {DagExRec.Site.ec bellLink (xLab false),
      DagExRec.Site.ec bellLink (zLab false)} ∧
    ∀ F : (noisy (ft false bell)).Real {DagExRec.Site.ec bellLink (xLab false),
      DagExRec.Site.ec bellLink (zLab false)},
      (noisy (ft false bell)).out F = fun x : Bool × Bool => if x.1 = x.2 then 1 / 2 else 0 := by
  obtain ⟨h1, -, h3⟩ := benign_pair false bell bellLink
  refine ⟨bellLink_cons ▸ h1, fun F => ?_⟩
  rw [h3 F, bell_ideal]

end Benign

end SemMal

end CSSTower
