/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.PrimePower
import FTQCLean.Stabilizer.EvenField
import FTQCLean.Symplectic.Reindex

/-!
# Propagation rules for `GF(q)` stabilizer codes

The rules of Calderbank–Rains–Shor–Sloane (Theorem 6) and Ketkar–Klappenecker–Kumar–Sarvepalli
(*Nonbinary stabilizer codes over finite fields*, Lemma 69 and Theorem 70) for true `GF(q)`
stabilizer codes, in odd and even characteristic:

* **Direct sum**: `[[n₁, k₁, d₁]]_q` and `[[n₂, k₂, d₂]]_q` give `[[n₁ + n₂, k₁ + k₂,
  min(d₁, d₂)]]_q`.
* **Lengthening**: `[[n, k, d]]_q` gives `[[n + 1, k, d]]_q`.
* **Subcode**: `[[n, k, d]]_q` with `k ≥ 1` gives `[[n, k - 1, d]]_q`.

The arguments live in the symplectic space over any field `K`. We write `Symp.Good V d` when every
vector of the symplectic dual `V^⊥` of weight `< d` lies in `V`. For a true stabilizer code this
is the distance condition (`FieldStabCode.distGE_iff_good`).
-/

open Module

namespace Symp

variable {K ι κ : Type*} [Field K] [Fintype ι] [Fintype κ] [DecidableEq K]

/-- Every vector of `V^⊥` of weight `< d` lies in `V`. -/
def Good (V : Submodule K (Symp ι K)) (d : ℕ) : Prop :=
  ∀ v ∈ dual V, weight v < d → v ∈ V

omit [DecidableEq K] in
theorem form_eq_fst_snd (u u' : Symp (ι ⊕ κ) K) :
    form u u' = form (fst u) (fst u') + form (snd u) (snd u') := by
  conv_lhs => rw [← sumElim_fst_snd u, ← sumElim_fst_snd u']
  exact form_sumElim _ _ _ _

/-- The direct sum of two subspaces of symplectic spaces. -/
def sumSub (V : Submodule K (Symp ι K)) (W : Submodule K (Symp κ K)) :
    Submodule K (Symp (ι ⊕ κ) K) :=
  (V.prod W).map sumEquiv.toLinearMap

omit [Fintype ι] [Fintype κ] [DecidableEq K] in
theorem mem_sumSub {V : Submodule K (Symp ι K)} {W : Submodule K (Symp κ K)}
    {u : Symp (ι ⊕ κ) K} : u ∈ sumSub V W ↔ fst u ∈ V ∧ snd u ∈ W := by
  constructor
  · rintro ⟨⟨v, w⟩, ⟨hv, hw⟩, rfl⟩
    simpa using ⟨hv, hw⟩
  · rintro ⟨hv, hw⟩
    exact ⟨(fst u, snd u), ⟨hv, hw⟩, by simp⟩

omit [Fintype ι] [Fintype κ] [DecidableEq K] in
theorem finrank_sumSub [Finite ι] [Finite κ] (V : Submodule K (Symp ι K))
    (W : Submodule K (Symp κ K)) : finrank K (sumSub V W) = finrank K V + finrank K W := by
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  rw [sumSub, ← (Submodule.equivMapOfInjective _ sumEquiv.injective _).finrank_eq,
    (Submodule.prodEquiv V W).finrank_eq, Module.finrank_prod]

omit [DecidableEq K] in
theorem isIsotropic_sumSub {V : Submodule K (Symp ι K)} {W : Submodule K (Symp κ K)}
    (hV : IsIsotropic V) (hW : IsIsotropic W) : IsIsotropic (sumSub V W) := by
  rw [isIsotropic_iff] at *
  intro u hu u' hu'
  rw [mem_sumSub] at hu hu'
  rw [form_eq_fst_snd, hV _ hu.1 _ hu'.1, hW _ hu.2 _ hu'.2, add_zero]

omit [DecidableEq K] in
theorem fst_mem_dual {V : Submodule K (Symp ι K)} {W : Submodule K (Symp κ K)}
    {u : Symp (ι ⊕ κ) K} (hu : u ∈ dual (sumSub V W)) : fst u ∈ dual V := by
  rw [mem_dual] at *
  intro v hv
  have := hu (sumElim v 0) (mem_sumSub.2 (by
    simp only [fst_sumElim, snd_sumElim]; exact ⟨hv, W.zero_mem⟩))
  rwa [form_eq_fst_snd, fst_sumElim, snd_sumElim, map_zero, LinearMap.zero_apply,
    add_zero] at this

omit [DecidableEq K] in
theorem snd_mem_dual {V : Submodule K (Symp ι K)} {W : Submodule K (Symp κ K)}
    {u : Symp (ι ⊕ κ) K} (hu : u ∈ dual (sumSub V W)) : snd u ∈ dual W := by
  rw [mem_dual] at *
  intro w hw
  have := hu (sumElim 0 w) (mem_sumSub.2 (by
    simp only [fst_sumElim, snd_sumElim]; exact ⟨V.zero_mem, hw⟩))
  rwa [form_eq_fst_snd, fst_sumElim, snd_sumElim, map_zero, LinearMap.zero_apply,
    zero_add] at this

/-- **Direct sum.** -/
theorem good_sumSub {V : Submodule K (Symp ι K)} {W : Submodule K (Symp κ K)} {d₁ d₂ : ℕ}
    (hV : Good V d₁) (hW : Good W d₂) : Good (sumSub V W) (min d₁ d₂) := by
  intro u hu hw
  have hwt := weight_sumElim (fst u) (snd u)
  rw [sumElim_fst_snd] at hwt
  refine mem_sumSub.2 ⟨hV _ (fst_mem_dual hu) ?_, hW _ (snd_mem_dual hu) ?_⟩ <;> omega

/-- The line spanned by `Z` on one register. -/
def zLine : Submodule K (Symp Unit K) := Submodule.span K {mk 0 1}

omit [DecidableEq K] in
theorem isIsotropic_zLine : IsIsotropic (zLine (K := K)) := by
  rw [isIsotropic_iff]
  intro v hv w hw
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hv
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hw
  simp [form_apply, smul_mk]

omit [DecidableEq K] in
theorem finrank_zLine : finrank K (zLine (K := K)) = 1 :=
  finrank_span_singleton (by simp [funext_iff])

omit [DecidableEq K] in
theorem dual_zLine : dual (zLine (K := K)) = zLine := by
  refine (Submodule.eq_of_le_of_finrank_le
    (isIsotropic_iff_le_dual.1 isIsotropic_zLine) ?_).symm
  have := finrank_add_finrank_dual (zLine (K := K))
  rw [finrank_zLine, Fintype.card_unit] at this
  rw [finrank_zLine]
  omega

theorem good_zLine (d : ℕ) : Good (zLine (K := K)) d := by
  intro v hv _
  rwa [dual_zLine] at hv

/-- **Subcode.** An isotropic subspace with `dim V < n` lies in an isotropic subspace of one more
dimension whose dual is contained in `V^⊥`; in particular the distance condition is inherited. -/
theorem exists_good_succ {V : Submodule K (Symp ι K)} (hV : IsIsotropic V)
    (hk : finrank K V < Fintype.card ι) {d : ℕ} (hd : Good V d) :
    ∃ V' : Submodule K (Symp ι K), IsIsotropic V' ∧ finrank K V' = finrank K V + 1 ∧
      Good V' d := by
  have hdim := finrank_add_finrank_dual V
  have hlt : V < dual V := by
    refine lt_of_le_of_ne (isIsotropic_iff_le_dual.1 hV) fun h => ?_
    rw [← h] at hdim
    omega
  obtain ⟨L, hL, hLV⟩ := IsConcreteLE.exists_of_lt hlt
  set V' := V ⊔ Submodule.span K {L}
  have hVdual : dual V' ≤ dual V := dual_le_dual le_sup_left
  have hV' : IsIsotropic V' := by
    rw [isIsotropic_iff_le_dual]
    refine sup_le ?_ ?_
    · intro w hw
      have hw' := mem_dual.1 (isIsotropic_iff_le_dual.1 hV hw)
      rw [mem_dual]
      intro v hv
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
      rw [map_add, LinearMap.add_apply, hw' a ha, map_smul, LinearMap.smul_apply,
        form_eq_zero_comm.1 (mem_dual.1 hL w hw), smul_zero, add_zero]
    · rw [Submodule.span_singleton_le_iff_mem, mem_dual]
      intro v hv
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
      rw [map_add, LinearMap.add_apply, mem_dual.1 hL a ha, map_smul,
        LinearMap.smul_apply, form_self, smul_zero, add_zero]
  refine ⟨V', hV', ?_, fun v hv hw => le_sup_left (a := V) (hd v (hVdual hv) hw)⟩
  have := Submodule.finrank_sup_add_finrank_inf_eq V (Submodule.span K {L})
  have hinf : V ⊓ Submodule.span K {L} = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hx, hxL⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hxL
    by_cases hc : c = 0
    · simp [hc]
    · exact absurd ((V.smul_mem_iff hc).1 hx) hLV
  have hL0 : L ≠ 0 := fun h => hLV (h ▸ V.zero_mem)
  rw [hinf, finrank_bot, finrank_span_singleton hL0] at this
  omega

end Symp

/-! ### `GF(q)` stabilizer codes, odd characteristic -/

namespace FieldStabCode

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Finite F] [DecidableEq F]
  [Algebra (ZMod p) F] {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem distGE_iff_good (S : FieldStabCode p F ι) (hS : S.IsTrue) {d : ℕ} :
    S.DistGE d ↔ Symp.Good (S.hatF hS) d := by
  rw [distGE_iff_symp, traceDual_hat_of_isTrue S hS]
  rfl

/-- A true code from an isotropic `GF(q)`-subspace with the distance condition. -/
theorem exists_of_good (hp : Odd p) (W : Submodule F (Symp ι F)) (hW : Symp.IsIsotropic W)
    {d : ℕ} (hd : Symp.Good W d) :
    ∃ (S : FieldStabCode p F ι) (hS : S.IsTrue),
      S.numLogicalF hS + finrank F W = Fintype.card ι ∧ S.DistGE d := by
  have hT := isTrue_ofIsotropicF hp W hW
  refine ⟨ofIsotropicF hp W hW, hT, ?_, ?_⟩
  · have h1 := (ofIsotropicF hp W hW).rankF_add_numLogicalF hT
    rw [rankF_ofIsotropicF] at h1
    omega
  · rw [distGE_iff_good _ hT, hatF_ofIsotropicF]
    exact hd

/-- **Direct sum** of true `GF(q)` codes, odd characteristic. -/
theorem exists_directSum (hp : Odd p) (S : FieldStabCode p F ι) (hS : S.IsTrue)
    (T : FieldStabCode p F κ) (hT : T.IsTrue) {d₁ d₂ : ℕ} (h₁ : S.DistGE d₁) (h₂ : T.DistGE d₂) :
    ∃ (U : FieldStabCode p F (ι ⊕ κ)) (hU : U.IsTrue),
      U.numLogicalF hU = S.numLogicalF hS + T.numLogicalF hT ∧ U.DistGE (min d₁ d₂) := by
  obtain ⟨U, hU, h1, h2⟩ := exists_of_good hp _
    (Symp.isIsotropic_sumSub (S.isIsotropic_hatF hS) (T.isIsotropic_hatF hT))
    (Symp.good_sumSub ((distGE_iff_good S hS).1 h₁) ((distGE_iff_good T hT).1 h₂))
  refine ⟨U, hU, ?_, h2⟩
  have hS' := S.rankF_add_numLogicalF hS
  have hT' := T.rankF_add_numLogicalF hT
  rw [Symp.finrank_sumSub, Fintype.card_sum] at h1
  rw [rankF] at hS' hT'
  omega

/-- **Lengthening** of true `GF(q)` codes, odd characteristic. -/
theorem exists_lengthen (hp : Odd p) (S : FieldStabCode p F ι) (hS : S.IsTrue) {d : ℕ}
    (h : S.DistGE d) :
    ∃ (U : FieldStabCode p F (ι ⊕ Unit)) (hU : U.IsTrue),
      U.numLogicalF hU = S.numLogicalF hS ∧ U.DistGE d := by
  obtain ⟨U, hU, h1, h2⟩ := exists_of_good hp _
    (Symp.isIsotropic_sumSub (S.isIsotropic_hatF hS) Symp.isIsotropic_zLine)
    (Symp.good_sumSub ((distGE_iff_good S hS).1 h) (Symp.good_zLine d))
  refine ⟨U, hU, ?_, by rwa [min_self] at h2⟩
  have hS' := S.rankF_add_numLogicalF hS
  rw [Symp.finrank_sumSub, Symp.finrank_zLine, Fintype.card_sum, Fintype.card_unit] at h1
  rw [rankF] at hS'
  omega

/-- **Subcode** of a true `GF(q)` code, odd characteristic. -/
theorem exists_subcode (hp : Odd p) (S : FieldStabCode p F ι) (hS : S.IsTrue)
    (hk : 1 ≤ S.numLogicalF hS) {d : ℕ} (h : S.DistGE d) :
    ∃ (U : FieldStabCode p F ι) (hU : U.IsTrue),
      U.numLogicalF hU + 1 = S.numLogicalF hS ∧ U.DistGE d := by
  have hS' := S.rankF_add_numLogicalF hS
  rw [rankF] at hS'
  obtain ⟨V', hV', hdim, hgood⟩ := Symp.exists_good_succ (S.isIsotropic_hatF hS) (by omega)
    ((distGE_iff_good S hS).1 h)
  obtain ⟨U, hU, h1, h2⟩ := exists_of_good hp V' hV' hgood
  exact ⟨U, hU, by omega, h2⟩

end FieldStabCode

/-! ### `GF(2^m)` stabilizer codes -/

namespace EvenFieldStabCode

variable {F : Type*} [Field F] [Finite F] [DecidableEq F] [Algebra (ZMod 2) F]
  {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem distGE_iff_good (S : EvenFieldStabCode F ι) (hS : S.IsTrue) {d : ℕ} :
    S.DistGE d ↔ Symp.Good (S.hatF hS) d := by
  rw [distGE_iff_symp, traceDual_hat_of_isTrue S hS]
  rfl

/-- A true code from an isotropic `GF(2^m)`-subspace with the distance condition. -/
theorem exists_of_good (W : Submodule F (Symp ι F)) (hW : Symp.IsIsotropic W)
    {d : ℕ} (hd : Symp.Good W d) :
    ∃ (S : EvenFieldStabCode F ι) (hS : S.IsTrue),
      S.numLogicalF hS + finrank F W = Fintype.card ι ∧ S.DistGE d := by
  have hT := isTrue_ofIsotropicF W hW
  refine ⟨ofIsotropicF W hW, hT, ?_, ?_⟩
  · have h1 := (ofIsotropicF W hW).rankF_add_numLogicalF hT
    rw [rankF_ofIsotropicF] at h1
    omega
  · rw [distGE_iff_good _ hT, hatF_ofIsotropicF]
    exact hd

/-- **Direct sum** of true `GF(2^m)` codes. -/
theorem exists_directSum (S : EvenFieldStabCode F ι) (hS : S.IsTrue)
    (T : EvenFieldStabCode F κ) (hT : T.IsTrue) {d₁ d₂ : ℕ} (h₁ : S.DistGE d₁)
    (h₂ : T.DistGE d₂) :
    ∃ (U : EvenFieldStabCode F (ι ⊕ κ)) (hU : U.IsTrue),
      U.numLogicalF hU = S.numLogicalF hS + T.numLogicalF hT ∧ U.DistGE (min d₁ d₂) := by
  obtain ⟨U, hU, h1, h2⟩ := exists_of_good _
    (Symp.isIsotropic_sumSub (S.isIsotropic_hatF hS) (T.isIsotropic_hatF hT))
    (Symp.good_sumSub ((distGE_iff_good S hS).1 h₁) ((distGE_iff_good T hT).1 h₂))
  refine ⟨U, hU, ?_, h2⟩
  have hS' := S.rankF_add_numLogicalF hS
  have hT' := T.rankF_add_numLogicalF hT
  rw [Symp.finrank_sumSub, Fintype.card_sum] at h1
  rw [rankF] at hS' hT'
  omega

/-- **Lengthening** of true `GF(2^m)` codes. -/
theorem exists_lengthen (S : EvenFieldStabCode F ι) (hS : S.IsTrue) {d : ℕ} (h : S.DistGE d) :
    ∃ (U : EvenFieldStabCode F (ι ⊕ Unit)) (hU : U.IsTrue),
      U.numLogicalF hU = S.numLogicalF hS ∧ U.DistGE d := by
  obtain ⟨U, hU, h1, h2⟩ := exists_of_good _
    (Symp.isIsotropic_sumSub (S.isIsotropic_hatF hS) Symp.isIsotropic_zLine)
    (Symp.good_sumSub ((distGE_iff_good S hS).1 h) (Symp.good_zLine d))
  refine ⟨U, hU, ?_, by rwa [min_self] at h2⟩
  have hS' := S.rankF_add_numLogicalF hS
  rw [Symp.finrank_sumSub, Symp.finrank_zLine, Fintype.card_sum, Fintype.card_unit] at h1
  rw [rankF] at hS'
  omega

/-- **Subcode** of a true `GF(2^m)` code. -/
theorem exists_subcode (S : EvenFieldStabCode F ι) (hS : S.IsTrue)
    (hk : 1 ≤ S.numLogicalF hS) {d : ℕ} (h : S.DistGE d) :
    ∃ (U : EvenFieldStabCode F ι) (hU : U.IsTrue),
      U.numLogicalF hU + 1 = S.numLogicalF hS ∧ U.DistGE d := by
  have hS' := S.rankF_add_numLogicalF hS
  rw [rankF] at hS'
  obtain ⟨V', hV', hdim, hgood⟩ := Symp.exists_good_succ (S.isIsotropic_hatF hS) (by omega)
    ((distGE_iff_good S hS).1 h)
  obtain ⟨U, hU, h1, h2⟩ := exists_of_good V' hV' hgood
  exact ⟨U, hU, by omega, h2⟩

end EvenFieldStabCode
