/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.KnillRecursiveLayout

/-!
# Knill's `C4/C6` scheme: dynamic layouts, one-position failures and the delivered block

This file prepares the derivation of the recursive layout of Knill's scheme (Knill, Nature 434,
39 (2005); Gottesman, Section 16.1, titled only; book lines L8921, L13867, L15313) from a circuit
model of the nested recursion, which is carried out in `FTQCLean.FT.KnillNestedFactory`. It has
three parts.

## A layout with dynamic disjointness

`KnillConcat.RecLayout.Sound` asks for a **static** region of every node of a block, the regions
of separated nodes being disjoint. In the circuit of Knill's scheme this cannot hold: two
consecutive teleportations of one block share the Bell pair between them (its first block is
measured by the first, its second block is the input of the second), so the gadgets of
consecutive steps always have overlapping regions; and the encoders of a verified Bell pair act
on all sub-blocks, while their single failures are charged to one sub-block. What the level
reduction really needs is weaker: on every fault path, the **causes chosen for the marks that
hold** have disjoint regions when the marks sit at separated nodes.

* `KnillConcat.RecLayout.CauseIn`, `KnillConcat.RecLayout.SoundD`: this dynamic form. Every
  explanation lies in the region of its gadget (`greg`), and on every fault path there is a
  choice `κ` of a region for every mark that holds, containing a cause of the mark, with
  disjoint regions at separated nodes.
* `KnillConcat.RecLayout.Sound.toSoundD`: the static layouts are dynamic ones.
* `KnillConcat.RecLayout.fail_soundD`, `prob_fail_leD`, `prob_fail_odd_leD`,
  `prob_all_fail_leD` (**the threshold of the recursive scheme with a dynamic layout**): the
  conclusions of `KnillConcat.RecLayout.fail_sound`, `prob_fail_le`, `prob_fail_odd_le` and
  `prob_all_fail_le` hold, with the same failure families and the same recursion `kb`.

## The verified preparation with failures at one position

`KnillConcat.VFaults.out_of_only` (`FTQCLean.FT.KnillVerifiedBell`) treats one failed unit.
In the circuit, one bad lower-level Bell pair between the last step of an encoder and the check
`CNOT` damages two units (the encoder output and the check) at the **same** sub-block.

* `KnillConcat.VFaults.OnPos`: all errors of the run are on the sub-block `p`, except possibly
  the whole error of one encoder `X`.
* `KnillConcat.VFaults.outA_of_onPos`, `outB_of_onPos`, `out_of_onPos` (**one arbitrary encoder
  and errors at one position**): if the run is accepted, the delivered Bell pair is, up to its
  stabilizer, damaged only on the sub-block `p`.

## The delivered block, physically

* `KnillConcat.glueRep`, `KnillConcat.glue_mem_N`, `KnillConcat.L_glue`: gluing representatives
  of the logical values of a frame of the top code gives a normalizer frame of the next level
  with the logical value of that frame.
* `KnillConcat.bellStab_glue` (**the stabilizer of the sub-block frames is a Bell stabilizer**):
  for a pair trivial on the Bell pair of the top code (`KnillConcat.TopCode.TrivBell`), the glued
  physical pair is a pair of normalizer frames of level `m + 1` with equal logical values.
* `KnillConcat.cov_glue`, `KnillConcat.cov_glue_rep` (**the physical cover of the delivered
  block**): the glued block `j ↦ rep (blockOf v j) + e j` with `v` on the sub-block `p` is covered
  by the node of `p` and by the covers of the output errors `e j` placed below their sub-blocks.
* `KnillConcat.delivered_split`: a delivered pair whose sub-block frames are trivial on the Bell
  pair of the top code up to `v` is a Bell stabilizer of level `m + 1` plus the glued pair of `v`.
* `KnillConcat.tpOut_bellStab`, `KnillConcat.tpOut_decF_of_eq_zero` (**the Bell stabilizer is
  harmless in the teleportation**): a Bell pair with a stabilizer `(s₁, s₂)`, `L s₂ = C (L s₁)`
  (twisted by `C`), teleports like the pair without it (with the ideal record shifted by `s₁`),
  up to a harmless frame, whatever the decoder; a correct flagged decoding teleports correctly.
  This justifies describing a delivered Bell pair by any representative modulo its stabilizer.
-/

open Finset KnillHTower PauliFrame

namespace KnillConcat

/-! ### Layouts with dynamic disjointness -/

namespace RecLayout

variable {Loc : Type*} [DecidableEq Loc] {Gd : ℕ → Type*} (Λ : RecLayout Loc Gd)

/-- **A cause of the mark `μ` of the gadget `g` inside the set `K`**: a faulty physical location
of `K` at a qubit, a failed local gadget (wrong, for a damaged mark) whose region lies in `K`, or
a Bell pair with a failed gadget in each half, their regions in `K`. -/
def CauseIn {m : ℕ} (g : Gd m) (Ψ : Finset Loc) (μ : Mark m) (K : Finset Loc) : Prop :=
  (nlev m μ.1 = 0 ∧ ∃ l ∈ Λ.phys g μ.1, l ∈ Ψ ∧ l ∈ K) ∨
  (nlev m μ.1 ≠ 0 ∧
    ((nlev m μ.1 < m ∧ ∃ h ∈ Λ.loc g μ.1,
        (if μ.2 then Λ.Wrong h Ψ else Λ.Fail h Ψ) ∧ Λ.greg h ⊆ K) ∨
      ∃ SS ∈ Λ.bell g μ.1, (∃ h ∈ SS.1, Λ.Fail h Ψ ∧ Λ.greg h ⊆ K) ∧
        ∃ h ∈ SS.2, Λ.Fail h Ψ ∧ Λ.greg h ⊆ K))

/-- **A layout with dynamic disjointness**: covered frames; every physical location, local
gadget and Bell pair of a gadget lies in its region, the two halves of a Bell pair in disjoint
regions; and on every fault path the marks that hold have causes in regions `κ μ` that are
disjoint at separated nodes. -/
structure SoundD : Prop where
  cov : ∀ m (g : Gd m) Ψ, Cov m (Λ.E g Ψ ∪ Λ.D g Ψ) (Λ.u g Ψ)
  phys_sub : ∀ m (g : Gd m) β, Λ.phys g β ⊆ Λ.greg g
  loc_sub : ∀ m (g : Gd m) β, ∀ h ∈ Λ.loc g β, Λ.greg h ⊆ Λ.greg g
  bell_sub : ∀ m (g : Gd m) β, ∀ SS ∈ Λ.bell g β,
    (∀ h ∈ SS.1, Λ.greg h ⊆ Λ.greg g) ∧ (∀ h ∈ SS.2, Λ.greg h ⊆ Λ.greg g) ∧
      ∀ h ∈ SS.1, ∀ h' ∈ SS.2, Disjoint (Λ.greg h) (Λ.greg h')
  cause : ∀ m (g : Gd m) Ψ, ∃ κ : Mark m → Finset Loc,
    (∀ μ, Holds (Λ.E g Ψ) (Λ.D g Ψ) μ → Λ.CauseIn g Ψ μ (κ μ)) ∧
    ∀ μ μ', Holds (Λ.E g Ψ) (Λ.D g Ψ) μ → Holds (Λ.E g Ψ) (Λ.D g Ψ) μ' →
      Sep m μ.1 μ'.1 → Disjoint (κ μ) (κ μ')

variable {Λ}

omit [DecidableEq Loc] in
/-- **Static layouts are dynamic layouts**, with the region of the node of a mark as its
region. -/
theorem Sound.toSoundD (hS : Λ.Sound) : Λ.SoundD where
  cov := hS.cov
  phys_sub m g β := (hS.phys_sub m g β).trans (hS.reg_root m g β)
  loc_sub m g β h hh := (hS.loc_sub m g β h hh).trans (hS.reg_root m g β)
  bell_sub m g β SS hSS := by
    obtain ⟨h1, h2, h3⟩ := hS.bell_sub m g β SS hSS
    exact ⟨fun h hh => (h1 h hh).trans (hS.reg_root m g β),
      fun h hh => (h2 h hh).trans (hS.reg_root m g β), h3⟩
  cause m g Ψ := by
    refine ⟨fun μ => Λ.reg g μ.1, fun μ hμ => ?_, fun μ μ' _ _ hsep => hS.reg_sep m g _ _ hsep⟩
    rcases hS.cause m g Ψ μ hμ with ⟨h0, l, hl, hlΨ⟩ |
        ⟨h0, ⟨hr, h, hh, hf⟩ | ⟨SS, hSS, ⟨h1, hh1, hf1⟩, h2, hh2, hf2⟩⟩
    · exact Or.inl ⟨h0, l, hl, hlΨ, hS.phys_sub m g μ.1 hl⟩
    · exact Or.inr ⟨h0, Or.inl ⟨hr, h, hh, hf, hS.loc_sub m g μ.1 h hh⟩⟩
    · have hb := hS.bell_sub m g μ.1 SS hSS
      exact Or.inr ⟨h0, Or.inr ⟨SS, hSS, ⟨h1, hh1, hf1, hb.1 h1 hh1⟩,
        h2, hh2, hf2, hb.2.1 h2 hh2⟩⟩

/-- The explanations of a mark lie in the region of its gadget. -/
theorem markFam_subD (hS : Λ.SoundD) {m : ℕ}
    (ih : ∀ k < m, ∀ h : Gd k, ∀ V ∈ (Λ.fam k h).1 ∪ (Λ.fam k h).2, V ⊆ Λ.greg h)
    (g : Gd m) (μ : Mark m) :
    ∀ V ∈ Λ.markFam (fun k _ h => Λ.fam k h) g μ, V ⊆ Λ.greg g := by
  intro V hV
  unfold markFam at hV
  by_cases h0 : nlev m μ.1 = 0
  · simp only [h0, ↓reduceDIte, mem_image] at hV
    obtain ⟨l, hl, rfl⟩ := hV
    exact singleton_subset_iff.2 (hS.phys_sub m g μ.1 hl)
  simp only [h0, ↓reduceDIte, mem_union] at hV
  rcases hV with hV | hV
  · by_cases hr : nlev m μ.1 < m
    · simp only [hr, ↓reduceDIte, mem_biUnion] at hV
      obtain ⟨h, hh, hV⟩ := hV
      exact (ih _ hr h V (mem_famPick hV)).trans (hS.loc_sub m g μ.1 h hh)
    · simp [hr] at hV
  · simp only [mem_biUnion, pairFam, mem_image, mem_filter] at hV
    obtain ⟨SS, hSS, ⟨V₁, V₂⟩, ⟨hV12, -⟩, rfl⟩ := hV
    obtain ⟨h1, hh1, hV1⟩ := mem_biUnion.1 (mem_product.1 hV12).1
    obtain ⟨h2, hh2, hV2⟩ := mem_biUnion.1 (mem_product.1 hV12).2
    have hb := hS.bell_sub m g μ.1 SS hSS
    exact union_subset ((ih _ (bell_lt h0) h1 V₁ (mem_union_left _ hV1)).trans (hb.1 h1 hh1))
      ((ih _ (bell_lt h0) h2 V₂ (mem_union_left _ hV2)).trans (hb.2.1 h2 hh2))

/-- The failure families of a gadget lie in its region. -/
theorem fam_subD (hS : Λ.SoundD) : ∀ (m : ℕ) (g : Gd m),
    ∀ V ∈ (Λ.fam m g).1 ∪ (Λ.fam m g).2, V ⊆ Λ.greg g := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro g V hV
    rw [fam_eq] at hV
    have key : ∀ (F : Finset (Finset (Mark m))),
        ∀ V ∈ glueFam F (Λ.markFam (fun k _ h => Λ.fam k h) g), V ⊆ Λ.greg g := by
      intro F V hV
      classical
      simp only [glueFam, mem_biUnion, mem_image, mem_filter] at hV
      obtain ⟨W, -, f, ⟨hf, -⟩, rfl⟩ := hV
      intro l hl
      simp only [mem_biUnion, mem_attach, true_and] at hl
      obtain ⟨⟨μ, hμ⟩, hl⟩ := hl
      exact markFam_subD hS ih g μ _ (mem_pi.1 hf μ hμ) hl
    rcases mem_union.1 hV with hV | hV
    · exact key _ V hV
    · exact key _ V hV

/-- **The explanation of a mark from a cause in `K`**, inside `K`. -/
theorem exists_markFamD (hS : Λ.SoundD) {m : ℕ}
    (ih : ∀ k < m, ∀ (h : Gd k) Ψ, (Λ.Fail h Ψ → ∃ V ∈ (Λ.fam k h).1, V ⊆ Ψ) ∧
      (Λ.Wrong h Ψ → ∃ V ∈ (Λ.fam k h).2, V ⊆ Ψ))
    (g : Gd m) (Ψ : Finset Loc) (μ : Mark m) {K : Finset Loc} (hμ : Λ.CauseIn g Ψ μ K) :
    ∃ V ∈ Λ.markFam (fun k _ h => Λ.fam k h) g μ, V ⊆ Ψ ∧ V ⊆ K := by
  have hsub : ∀ k < m, ∀ h : Gd k, ∀ V ∈ (Λ.fam k h).1 ∪ (Λ.fam k h).2, V ⊆ Λ.greg h :=
    fun k _ h => fam_subD hS k h
  rcases hμ with ⟨h0, l, hl, hlΨ, hlK⟩ |
      ⟨h0, ⟨hr, h, hh, hfail, hK⟩ | ⟨SS, hSS, ⟨h1, hh1, hf1, hK1⟩, h2, hh2, hf2, hK2⟩⟩
  · refine ⟨{l}, ?_, singleton_subset_iff.2 hlΨ, singleton_subset_iff.2 hlK⟩
    unfold markFam
    simp only [h0, ↓reduceDIte]
    exact mem_image_of_mem _ hl
  · have hex : ∃ V ∈ famPick μ.2 (Λ.fam _ h), V ⊆ Ψ := by
      cases hb : μ.2
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hfail
        exact (ih _ hr h Ψ).1 hfail
      · simp only [hb, ↓reduceIte] at hfail
        exact (ih _ hr h Ψ).2 hfail
    obtain ⟨V, hV, hVΨ⟩ := hex
    refine ⟨V, ?_, hVΨ, (hsub _ hr h V (mem_famPick hV)).trans hK⟩
    unfold markFam
    simp only [h0, ↓reduceDIte, hr]
    exact mem_union_left _ (mem_biUnion.2 ⟨h, hh, hV⟩)
  · have hk := bell_lt h0
    obtain ⟨V₁, hV₁, hV₁Ψ⟩ := (ih _ hk h1 Ψ).1 hf1
    obtain ⟨V₂, hV₂, hV₂Ψ⟩ := (ih _ hk h2 Ψ).1 hf2
    have hb := hS.bell_sub m g μ.1 SS hSS
    have hd : Disjoint V₁ V₂ := (hb.2.2 h1 hh1 h2 hh2).mono
      (hsub _ hk h1 V₁ (mem_union_left _ hV₁)) (hsub _ hk h2 V₂ (mem_union_left _ hV₂))
    refine ⟨V₁ ∪ V₂, ?_, union_subset hV₁Ψ hV₂Ψ,
      union_subset ((hsub _ hk h1 V₁ (mem_union_left _ hV₁)).trans hK1)
        ((hsub _ hk h2 V₂ (mem_union_left _ hV₂)).trans hK2)⟩
    unfold markFam
    simp only [h0, ↓reduceDIte]
    exact mem_union_right _ (mem_biUnion.2 ⟨SS, hSS, mem_pairFam (mem_biUnion.2 ⟨h1, hh1, hV₁⟩)
      (mem_biUnion.2 ⟨h2, hh2, hV₂⟩) hd⟩)

/-- **Soundness of the failure families with a dynamic layout**: a decoding that is not correct
(wrong) contains a member of the failure family `.1` (`.2`) of its gadget. -/
theorem fail_soundD (hS : Λ.SoundD) : ∀ (m : ℕ) (g : Gd m) (Ψ : Finset Loc),
    (Λ.Fail g Ψ → ∃ V ∈ (Λ.fam m g).1, V ⊆ Ψ) ∧ (Λ.Wrong g Ψ → ∃ V ∈ (Λ.fam m g).2, V ⊆ Ψ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro g Ψ
    have hwit := decF_wit m (Λ.E g Ψ) (Λ.D g Ψ) (Λ.u g Ψ) (hS.cov m g Ψ)
    obtain ⟨κ, hκ, hdisj⟩ := hS.cause m g Ψ
    have glue : ∀ F : Finset (Finset (Mark m)), Anti F → ∀ W ∈ F,
        (∀ μ ∈ W, Holds (Λ.E g Ψ) (Λ.D g Ψ) μ) →
        ∃ V ∈ glueFam F (Λ.markFam (fun k _ h => Λ.fam k h) g), V ⊆ Ψ := by
      intro F hF W hW hh
      classical
      let V : Mark m → Finset Loc := fun μ =>
        if h : Holds (Λ.E g Ψ) (Λ.D g Ψ) μ then
          (exists_markFamD hS ih g Ψ μ (hκ μ h)).choose else ∅
      have hV : ∀ μ ∈ W, V μ ∈ Λ.markFam (fun k _ h => Λ.fam k h) g μ ∧ V μ ⊆ Ψ ∧
          V μ ⊆ κ μ := fun μ hμ => by
        simp only [V, hh μ hμ, ↓reduceDIte]
        exact (exists_markFamD hS ih g Ψ μ (hκ μ (hh μ hμ))).choose_spec
      refine ⟨W.biUnion V, mem_glueFam hW V (fun μ hμ => (hV μ hμ).1) fun μ hμ μ' hμ' hne =>
        ?_, biUnion_subset.2 fun μ hμ => (hV μ hμ).2.1⟩
      exact (hdisj μ μ' (hh μ hμ) (hh μ' hμ') (hF W hW μ hμ μ' hμ' hne)).mono
        (hV μ hμ).2.2 (hV μ' hμ').2.2
    refine ⟨fun hf => ?_, fun hf => ?_⟩
    · obtain ⟨W, hW, hh⟩ := hwit.1 hf
      rw [fam_eq]
      exact glue _ (witF_sep m).1 W hW hh
    · obtain ⟨W, hW, hh⟩ := hwit.2 hf.1 hf.2
      rw [fam_eq]
      exact glue _ (witF_sep m).2 W hW hh

section Threshold

variable [Fintype Loc] {w : Finset Loc → ℝ} {p : Loc → ℝ} {c d : ℕ} {r : ℝ}

open scoped Classical in
/-- **The decoding of a level-`n` gadget fails rarely** (dynamic layout): with probability at
most `(kb c d r n).1`, and it is wrong with probability at most `(kb c d r n).2`. -/
theorem prob_fail_leD (hw : IsLocalStochastic w p) (hC : Λ.Counts p c d r) (hS : Λ.SoundD)
    {n : ℕ} (g : Gd n) :
    ∑ Ψ with Λ.Fail g Ψ, w Ψ ≤ (kb c d r n).1 ∧ ∑ Ψ with Λ.Wrong g Ψ, w Ψ ≤ (kb c d r n).2 :=
  ⟨(hw.sum_le_sum_of_exists_subset _ _ fun Ψ h => (fail_soundD hS n g Ψ).1 h).trans
      (wt_fam_le hC n g).1,
    (hw.sum_le_sum_of_exists_subset _ _ fun Ψ h => (fail_soundD hS n g Ψ).2 h).trans
      (wt_fam_le hC n g).2⟩

open scoped Classical in
/-- **The threshold of Knill's recursive scheme with a dynamic layout.** With `κ = kκ c d` and
`κ (4 + d) r ≤ 1`, the decoding of a level-`(2 k + 1)` gadget fails with probability at most
`(κ (4 + d) r) ^ (2 ^ k) / κ`. -/
theorem prob_fail_odd_leD (hw : IsLocalStochastic w p) (hC : Λ.Counts p c d r) (hS : Λ.SoundD)
    (hr1 : kκ c d * ((4 + d) * r) ≤ 1) (k : ℕ) (g : Gd (2 * k + 1)) :
    ∑ Ψ with Λ.Fail g Ψ, w Ψ ≤ (kκ c d * ((4 + d) * r)) ^ (2 ^ k) / kκ c d :=
  (prob_fail_leD hw hC hS g).1.trans
    (kb_odd_le (Nat.cast_nonneg c) (Nat.cast_nonneg d) hC.r_nonneg hr1 k).1

open scoped Classical in
/-- **Failed gadgets with disjoint regions are jointly local stochastic** (dynamic layout). -/
theorem prob_all_fail_leD (hw : IsLocalStochastic w p) (hC : Λ.Counts p c d r) (hS : Λ.SoundD)
    {ι : Type*} (T : Finset ι) (lev : ι → ℕ) (g : (i : ι) → Gd (lev i))
    (hdisj : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (Λ.greg (g i)) (Λ.greg (g j))) :
    ∑ Ψ with ∀ i ∈ T, Λ.Fail (g i) Ψ, w Ψ ≤ ∏ i ∈ T, (kb c d r (lev i)).1 := by
  refine (hw.sum_le_prod_of_disjoint_witness T (fun i => (Λ.fam (lev i) (g i)).1) _
    fun Ψ hΨ => ?_).trans ?_
  · let V : ι → Finset Loc := fun i =>
      if h : i ∈ T then ((fail_soundD hS _ (g i) Ψ).1 (hΨ i h)).choose else ∅
    have hV : ∀ i ∈ T, V i ∈ (Λ.fam (lev i) (g i)).1 ∧ V i ⊆ Ψ := fun i hi => by
      simp only [V, hi, ↓reduceDIte]
      exact ((fail_soundD hS _ (g i) Ψ).1 (hΨ i hi)).choose_spec
    refine ⟨V, hV, fun i hi j hj hij => (hdisj i hi j hj hij).mono ?_ ?_⟩
    · exact fam_subD hS _ (g i) _ (mem_union_left _ (hV i hi).1)
    · exact fam_subD hS _ (g j) _ (mem_union_left _ (hV j hj).1)
  · exact prod_le_prod₀ (fun i _ => wt_nonneg hC.rate_nonneg _) fun i _ =>
      (wt_fam_le hC (lev i) (g i)).1

end Threshold

end RecLayout

/-! ### The verified preparation with failures at one position -/

namespace VFaults

variable {M A : Type} (c : TopCode M A) (φ : VFaults M A)

/-- **All errors of the run are on the sub-block `p`**, except possibly the error of the encoder
`X` (`some 0, 1, 2, 3` for `A`, `A'`, `B`, `B'`), which is arbitrary. -/
def OnPos (X : Option (Fin 4)) (p : M) : Prop :=
  (X ≠ some 0 → OnBlocks {p} φ.encA) ∧ (X ≠ some 1 → OnBlocks {p} φ.encA') ∧
  (X ≠ some 2 → OnBlocks {p} φ.encB) ∧ (X ≠ some 3 → OnBlocks {p} φ.encB') ∧
  OnBlocks {p} φ.cnA' ∧ OnBlocks {p} φ.cnA ∧ OnBlocks {p} φ.cnB ∧ OnBlocks {p} φ.cnB' ∧
  OnBlocks {p} φ.msA' ∧ OnBlocks {p} φ.msB' ∧ OnBlocks {p} φ.fA ∧ OnBlocks {p} φ.fB

variable {c φ}

theorem outA_eq : φ.outA = φ.encA + px φ.encA' + φ.cnA := by
  simp only [outA, cnotFrame_eq]

theorem chkA_eq : φ.chkA = φ.encA' + pz φ.encA + φ.cnA' + φ.msA' := by
  simp only [chkA, cnotFrame_eq]

theorem outB_eq : φ.outB = φ.encB + pz φ.encB' + φ.cnB := by
  simp only [outB, cnotFrame_eq]

theorem chkB_eq : φ.chkB = φ.encB' + px φ.encB + φ.cnB' + φ.msB' := by
  simp only [chkB, cnotFrame_eq]

/-- **The block `A` after its check, with errors at one position and one arbitrary encoder**: up
to a frame trivial on `|+̄+̄⟩` it carries an error only on the sub-block `p`. -/
theorem outA_of_onPos (hc : c.IsCSS) (hcomp : c.Completes) {X : Option (Fin 4)} {p : M}
    (h : φ.OnPos X p) (hacc : c.TrivP (pz φ.chkA)) :
    ∃ w, OnBlocks {p} w ∧ c.TrivP (φ.outA + w) := by
  obtain ⟨h0, h1, -, -, hcA', hcA, -, -, hmA, -, -, -⟩ := h
  by_cases hX0 : X = some 0
  · have he1 := h1 (by rw [hX0]; decide)
    set corr := pz φ.encA' + pz φ.cnA' + pz φ.msA'
    have hcorr : OnBlocks {p} corr := (he1.pz.add hcA'.pz).add hmA.pz
    have hpe : pz (φ.encA + corr) = pz φ.chkA := by
      simp only [corr, chkA_eq, map_add, pz_pz]
      f2_abel
    obtain ⟨w, hw, ht⟩ := TopCode.exists_trivP_add hc hcomp (e := φ.encA + corr)
      (by rw [hpe]; exact ⟨hacc.1, TopCode.L_pz_eq_zero hc hacc⟩) p
    refine ⟨corr + px φ.encA' + φ.cnA + w, ((hcorr.add he1.px).add hcA).add hw, ?_⟩
    rw [outA_eq]
    convert ht using 1
    f2_abel
  by_cases hX1 : X = some 1
  · have he0 := h0 (by rw [hX1]; decide)
    obtain ⟨w, hw, ht⟩ := TopCode.exists_trivP_add hc hcomp (e := px φ.encA')
      (by rw [pz_px]; exact ⟨zero_mem _, map_zero _⟩) p
    refine ⟨φ.encA + φ.cnA + w, (he0.add hcA).add hw, ?_⟩
    rw [outA_eq]
    convert ht using 1
    f2_abel
  · have he0 := h0 hX0
    have he1 := h1 hX1
    refine ⟨φ.outA, ?_, ?_⟩
    · rw [outA_eq]
      exact (he0.add he1.px).add hcA
    · rw [f2_add_self]
      exact TopCode.trivP_zero

/-- **The block `B` after its check, with errors at one position and one arbitrary encoder**: up
to a frame trivial on `|0̄0̄⟩` it carries an error only on the sub-block `p`. -/
theorem outB_of_onPos (hc : c.IsCSS) (hcomp : c.Completes) {X : Option (Fin 4)} {p : M}
    (h : φ.OnPos X p) (hacc : c.Triv0 (px φ.chkB)) :
    ∃ w, OnBlocks {p} w ∧ c.Triv0 (φ.outB + w) := by
  obtain ⟨-, -, h2, h3, -, -, hcB, hcB', -, hmB, -, -⟩ := h
  by_cases hX2 : X = some 2
  · have he3 := h3 (by rw [hX2]; decide)
    set corr := px φ.encB' + px φ.cnB' + px φ.msB'
    have hcorr : OnBlocks {p} corr := (he3.px.add hcB'.px).add hmB.px
    have hpe : px (φ.encB + corr) = px φ.chkB := by
      simp only [corr, chkB_eq, map_add, px_px]
      f2_abel
    obtain ⟨w, hw, ht⟩ := TopCode.exists_triv0_add hc hcomp (e := φ.encB + corr)
      (by rw [hpe]; exact ⟨hacc.1, TopCode.L_px_eq_zero hc hacc⟩) p
    refine ⟨corr + pz φ.encB' + φ.cnB + w, ((hcorr.add he3.pz).add hcB).add hw, ?_⟩
    rw [outB_eq]
    convert ht using 1
    f2_abel
  by_cases hX3 : X = some 3
  · have he2 := h2 (by rw [hX3]; decide)
    obtain ⟨w, hw, ht⟩ := TopCode.exists_triv0_add hc hcomp (e := pz φ.encB')
      (by rw [px_pz]; exact ⟨zero_mem _, map_zero _⟩) p
    refine ⟨φ.encB + φ.cnB + w, (he2.add hcB).add hw, ?_⟩
    rw [outB_eq]
    convert ht using 1
    f2_abel
  · have he2 := h2 hX2
    have he3 := h3 hX3
    refine ⟨φ.outB, ?_, ?_⟩
    · rw [outB_eq]
      exact (he2.add he3.pz).add hcB
    · rw [f2_add_self]
      exact TopCode.triv0_zero

/-- **The verified preparation with errors at one position and one arbitrary encoder**: if the
run is accepted, the delivered Bell pair is, up to its stabilizer, damaged only on the sub-block
`p` of each of its two blocks. With `X = none` acceptance is not needed. -/
theorem out_of_onPos (hc : c.IsCSS) (hcomp : c.Completes) {X : Option (Fin 4)} {p : M}
    (h : φ.OnPos X p) (hacc : φ.Accepted c) :
    ∃ vA vB, OnBlocks {p} vA ∧ OnBlocks {p} vB ∧ c.TrivBell (φ.out.1 + vA) (φ.out.2 + vB) := by
  obtain ⟨wA, hwA, hA⟩ := outA_of_onPos hc hcomp h hacc.1
  obtain ⟨wB, hwB, hB⟩ := outB_of_onPos hc hcomp h hacc.2
  have hfA : OnBlocks {p} φ.fA := h.2.2.2.2.2.2.2.2.2.2.1
  have hfB : OnBlocks {p} φ.fB := h.2.2.2.2.2.2.2.2.2.2.2
  have hw := OnBlocks.cnotFrame hwA hwB
  refine ⟨(cnotFrame wA wB).1 + φ.fA, (cnotFrame wA wB).2 + φ.fB, hw.1.add hfA, hw.2.add hfB, ?_⟩
  have h' := TopCode.trivBell_cnotFrame hc hA hB
  rw [cnotFrame_add] at h'
  convert h' using 1
  · change (cnotFrame φ.outA φ.outB).1 + φ.fA + ((cnotFrame wA wB).1 + φ.fA) = _
    simp only [Prod.fst_add]
    f2_abel
  · change (cnotFrame φ.outA φ.outB).2 + φ.fB + ((cnotFrame wA wB).2 + φ.fB) = _
    simp only [Prod.snd_add]
    f2_abel

end VFaults

/-! ### The delivered block, physically -/

section Physical

variable {m : ℕ} (rep : Symp (KA m) F2 →ₗ[F2] Symp (Pos m) F2)

theorem blockOf_add {M A : Type} (v w : Symp (M × A) F2) (j : M) :
    blockOf (v + w) j = blockOf v j + blockOf w j := rfl

@[simp] theorem blockOf_zero {M A : Type} (j : M) : blockOf (0 : Symp (M × A) F2) j = 0 := rfl

/-- The glued block of the representatives of the logical values of a frame of the top code. -/
def glueRep (v : Symp (Lev m × KA m) F2) : Symp (Pos (m + 1)) F2 :=
  glue fun j => rep (blockOf v j)

theorem glueRep_add (v w : Symp (Lev m × KA m) F2) :
    glueRep rep (v + w) = glueRep rep v + glueRep rep w := by
  have h : (fun j => rep (blockOf (v + w) j)) =
      (fun j => rep (blockOf v j)) + fun j => rep (blockOf w j) := by
    funext j
    simp [blockOf_add]
  rw [glueRep, h, glue_add]
  rfl

theorem lift_glueRep (hrep : IsRep rep) (v : Symp (Lev m × KA m) F2) :
    lift m (glueRep rep v) = v := by
  rw [lift_apply]
  have h : (fun j => L m (res j (glueRep rep v))) = blockOf v := by
    funext j
    rw [glueRep, res_glue, (hrep _).2]
  rw [h, assemble_blockOf]

/-- **Glued representatives of a normalizer frame of the top code** form a normalizer frame of
the next level. -/
theorem glue_mem_N (hrep : IsRep rep) {v : Symp (Lev m × KA m) F2} (hv : v ∈ (top m).N) :
    glueRep rep v ∈ N (m + 1) :=
  mem_N_succ.2 ⟨fun j => by rw [glueRep, res_glue]; exact (hrep _).1,
    by rw [lift_glueRep rep hrep]; exact hv⟩

/-- **The logical value of glued representatives** is the logical value of the top-code frame. -/
theorem L_glue (hrep : IsRep rep) (v : Symp (Lev m × KA m) F2) :
    L (m + 1) (glueRep rep v) = (top m).L v := by
  rw [L_succ, lift_glueRep rep hrep]

/-- **The stabilizer of the sub-block frames of a Bell pair is a Bell stabilizer of the next
level**: a pair of top-code frames trivial on the encoded Bell pair glues to a pair of
normalizer frames of level `m + 1` with equal logical values. -/
theorem bellStab_glue (hrep : IsRep rep) {a b : Symp (Lev m × KA m) F2}
    (h : (top m).TrivBell a b) :
    glueRep rep a ∈ N (m + 1) ∧ glueRep rep b ∈ N (m + 1) ∧
      L (m + 1) (glueRep rep a) = L (m + 1) (glueRep rep b) :=
  ⟨glue_mem_N rep hrep h.1, glue_mem_N rep hrep h.2.1, by
    rw [L_glue rep hrep, L_glue rep hrep, h.2.2]⟩

/-- **The delivered pair splits into a Bell stabilizer and a representative**: if `o + v` is
trivial on the Bell pair of the top code, the glued physical pair of `o` (with output errors
`eA`, `eB`) is a Bell stabilizer of level `m + 1` plus the glued pair of `v` with the same output
errors. -/
theorem delivered_split (hrep : IsRep rep) {oA oB vA vB : Symp (Lev m × KA m) F2}
    (h : (top m).TrivBell (oA + vA) (oB + vB)) (eA eB : Lev m → Symp (Pos m) F2) :
    ∃ s₁ s₂, s₁ ∈ N (m + 1) ∧ s₂ ∈ N (m + 1) ∧ L (m + 1) s₁ = L (m + 1) s₂ ∧
      glue (fun j => rep (blockOf oA j) + eA j) =
        s₁ + glue (fun j => rep (blockOf vA j) + eA j) ∧
      glue (fun j => rep (blockOf oB j) + eB j) =
        s₂ + glue (fun j => rep (blockOf vB j) + eB j) := by
  obtain ⟨h1, h2, h3⟩ := bellStab_glue rep hrep h
  refine ⟨_, _, h1, h2, h3, ?_, ?_⟩
  · rw [glueRep, ← glue_add]
    congr 1
    funext j
    simp only [Pi.add_apply, blockOf_add, map_add]
    f2_abel
  · rw [glueRep, ← glue_add]
    congr 1
    funext j
    simp only [Pi.add_apply, blockOf_add, map_add]
    f2_abel

/-- **A glued frame is covered** when its sub-blocks are covered below their nodes. -/
theorem cov_glue {D : Finset (Node (m + 1))} {f : Lev m → Symp (Pos m) F2}
    (h : ∀ j, Cov m (nsub j D) (f j)) : Cov (m + 1) D (glue f) :=
  Or.inr fun j => by rw [res_glue]; exact h j

/-- **The physical cover of a delivered block**: the glued block `j ↦ rep (blockOf v j) + e j`,
with `v` on the sub-block `p` (and the node of `p` damaged unless `v = 0`), is covered when the
output errors `e j` are covered below their sub-blocks. -/
theorem cov_glue_rep {D : Finset (Node (m + 1))} {v : Symp (Lev m × KA m) F2} {p : Lev m}
    (hv : OnBlocks {p} v) (hp : v = 0 ∨ child p (root m) ∈ D) {e : Lev m → Symp (Pos m) F2}
    (he : ∀ j, Cov m (nsub j D) (e j)) :
    Cov (m + 1) D (glue fun j => rep (blockOf v j) + e j) := by
  refine cov_glue fun j => ?_
  by_cases hj : j = p ∧ child p (root m) ∈ D
  · obtain ⟨rfl, hD⟩ := hj
    exact cov_of_root m _ (mem_nsub.2 hD)
  · have h0 : blockOf v j = 0 := by
      rcases hp with rfl | hD
      · rfl
      · have hjp : j ∉ ({p} : Finset (Lev m)) := by
          rw [mem_singleton]
          exact fun h => hj ⟨h, hD⟩
        funext s
        rcases s with a | a
        · exact (hv (j, a) hjp).1
        · exact (hv (j, a) hjp).2
    rw [h0, map_zero, zero_add]
    exact he j

end Physical

/-! ### The Bell stabilizer is harmless in the teleportation -/

section Teleport

variable {n : ℕ} (rep : Symp (KA n) F2 →ₗ[F2] Symp (Pos n) F2)

/-- **The output of a teleportation with the decoder `D`** (for instance Knill's flagged decoder
`decF knillCorr n E`): the second Bell block `a₂`, the by-product `C (L ρ₀)` of the ideal record
`ρ₀`, and the decoded correction applied as a Pauli frame (`0` when flagged). -/
noncomputable def tpOut (D : Symp (Pos n) F2 → Option (Symp (KA n) F2))
    (C : Symp (KA n) F2 →ₗ[F2] Symp (KA n) F2) (ρ₀ R a₂ : Symp (Pos n) F2) : Symp (Pos n) F2 :=
  a₂ + rep (C (L n ρ₀)) + rep (C ((D R).getD 0))

/-- `KnillConcat.knillOut` is `tpOut` with the unflagged decoder, followed by the correction
faults. -/
theorem knillOut_eq_tpOut (C : Symp (KA n) F2 →ₗ[F2] Symp (KA n) F2)
    (ρ₀ R a₂ corr : Symp (Pos n) F2) :
    knillOut rep C ρ₀ R a₂ corr = tpOut rep (dec knillCorr n) C ρ₀ R a₂ + corr := rfl

/-- **The Bell stabilizer is harmless in the teleportation.** If the Bell pair carries the
stabilizer `(s₁, s₂)` (normalizer frames with `L s₂ = C (L s₁)`, a pair twisted by `C`), the
teleportation equals the one through the pair without it, with the ideal record `ρ₀ + s₁` (a
normalizer frame, as the ideal record must be), up to a harmless frame; and the record is the
same. Whatever the decoder, a Bell pair may be described by any representative modulo its
stabilizer. -/
theorem tpOut_bellStab (hrep : IsRep rep) (D : Symp (Pos n) F2 → Option (Symp (KA n) F2))
    (C : Symp (KA n) F2 →ₗ[F2] Symp (KA n) F2) {s₁ s₂ : Symp (Pos n) F2} (hs₂ : s₂ ∈ N n)
    (hL : L n s₂ = C (L n s₁)) (ρ₀ l g a₂ : Symp (Pos n) F2) :
    ∃ h, Harmless n h ∧
      tpOut rep D C ρ₀ (ρ₀ + l + s₁ + g) (s₂ + a₂) =
        tpOut rep D C (ρ₀ + s₁) ((ρ₀ + s₁) + l + g) a₂ + h := by
  refine ⟨s₂ + rep (C (L n s₁)), ⟨(N n).add_mem hs₂ (hrep _).1, ?_⟩, ?_⟩
  · rw [map_add, (hrep _).2, hL, f2_add_self]
  · have hR : ρ₀ + l + s₁ + g = (ρ₀ + s₁) + l + g := by abel
    simp only [tpOut, hR, map_add]
    f2_abel

/-- **A correct flagged decoding teleports correctly through a Bell pair with a stabilizer**: if
the record fault `g` decodes to `0` with the flags `E`, the output is the representative of the
logical frame `C (L l)` of the input, the error `a₂` of the second Bell block, and a harmless
frame. -/
theorem tpOut_decF_of_eq_zero (hrep : IsRep rep) (E : Finset (Node n))
    (C : Symp (KA n) F2 →ₗ[F2] Symp (KA n) F2) {ρ₀ l s₁ s₂ g : Symp (Pos n) F2}
    (hρ : ρ₀ ∈ N n) (hl : l ∈ N n) (hs₁ : s₁ ∈ N n) (hs₂ : s₂ ∈ N n)
    (hL : L n s₂ = C (L n s₁)) (hg : decF knillCorr n E g = some 0) (a₂ : Symp (Pos n) F2) :
    ∃ h, Harmless n h ∧
      tpOut rep (decF knillCorr n E) C ρ₀ (ρ₀ + l + s₁ + g) (s₂ + a₂) =
        rep (C (L n l)) + a₂ + h := by
  refine ⟨s₂ + rep (C (L n s₁)), ⟨(N n).add_mem hs₂ (hrep _).1, ?_⟩, ?_⟩
  · rw [map_add, (hrep _).2, hL, f2_add_self]
  · have hdec : decF knillCorr n E (ρ₀ + l + s₁ + g) = some (L n (ρ₀ + l + s₁)) := by
      rw [decF_add knillCorr n E ((N n).add_mem ((N n).add_mem hρ hl) hs₁), hg]
      simp
    simp only [tpOut, hdec, Option.getD_some, map_add]
    f2_abel

end Teleport

end KnillConcat
