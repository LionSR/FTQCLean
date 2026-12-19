/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.MagicRates
import FTQCLean.FT.Hamiltonian.UnivRates
import FTQCLean.FT.Hamiltonian.UnivModel
import FTQCSkel.FT.LateMagic.Tower

/-!
# Rates and Hamiltonian models of the tower with late magic states

Lemma 15.7 (Gottesman, eqs. (15.91)-(15.96)) and the Hamiltonian model of Definition 15.2 for the
tower `LateMagic.jlevelW`: the statements of `QHam.isLocallyBounded_jbad`,
`QHam.exists_rates_jpushW` and `QHam.exists_ffHamModelW`, for the invariants `LateMagic.JGood`
(no minimal rank of the first locations) and the schedule with late encoders.
-/

open Matrix Finset

namespace LateMagic

open Matrix Finset
open CSSTower HTower STower ATower MTower MInj QCoh CoherentTower AmplitudeRep
open DagExRec
open Finset
open CSSTower HTower STower ATower MTower MInj QCoh
open QCoh CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
open MTower MInj
open QHam MInj

universe u

section

variable {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]

open Classical in
/-- **The bad locations of a level with an injection prefix.** For faults `Φ` of the next level,
the bad locations are the bad locations of the faults of `Φ` in the simulation, together with
the first location on every register qubit whose encoder has a fault: such a location consumes
no error correction of an earlier rectangle, so its seven faulty gadget locations make it bad
and change no other truncated extended rectangle. -/
theorem jbad_eq (lv : JLevel A R) (hg : JGood A lv) (Φ : Finset lv.next.B.L) :
    jbad lv Φ = badX (fixT lv.B lv.regT).nodup
        (Φ.preimage (Sum.inr : (sft (fixT lv.B lv.regT)).L → lv.next.B.L)
          Sum.inr_injective.injOn) ∪
      (univ.filter fun r => ∃ k, (Sum.inl (r, k) : lv.next.B.L) ∈ Φ).image lv.wl := by
  set C := fixT lv.B lv.regT with hC
  set G : Finset (sft C).L := univ.filter fun s => ∃ r, (∃ k, Sum.inl (r, k) ∈ Φ) ∧
    ∃ i : Fin 7, s = gs C.prog (lv.wl r) (Sum.inr (false, i)) with hGdef
  have hphi : phiS C lv.wl Φ = Φ.preimage Sum.inr Sum.inr_injective.injOn ∪ G := by
    ext s
    unfold phiS
    simp only [mem_filter, mem_univ, true_and, mem_union, hGdef]
    exact or_congr_left Finset.mem_preimage.symm
  unfold jbad
  rw [hphi]
  refine bad_union_gad _ (fun x hx => ?_) (fun k hk => ?_) (fun j hj => ?_)
  · obtain ⟨r, hr, i, rfl⟩ := (mem_filter.mp hx).2
    exact ⟨lv.wl r, mem_image.mpr ⟨r, mem_filter.mpr ⟨mem_univ _, hr⟩, rfl⟩, _, rfl⟩
  · obtain ⟨r, -, hr⟩ := mem_image.mp hk
    obtain ⟨P1, P2, he, h1⟩ := firstOn_fixP (lv.mem_regT r) (hg.first r)
    have hn := k.nextUse_eq
    have ho := k.property.1
    have hnd := C.nodup
    change (fixP lv.regT lv.B.prog).map Prod.fst |>.Nodup at hnd
    change BitTower.nextUse (skel (fixP lv.regT lv.B.prog)) _ _ = _ at hn
    change _ ∈ BitTower.outs (skel (fixP lv.regT lv.B.prog)) _ at ho
    rw [he] at hn ho hnd
    exact nextUse_ne_of_firstOn hnd h1 ho (hn.trans (congrArg some hr.symm))
  · obtain ⟨r, hr, rfl⟩ := mem_image.mp hj
    refine ⟨univ.image fun i : Fin 7 => gs C.prog (lv.wl r) (Sum.inr (false, i)),
      fun x hx => ?_, ?_, fun x hx => ?_⟩
    · obtain ⟨i, -, rfl⟩ := mem_image.mp hx
      exact mem_filter.mpr ⟨mem_univ _, r, (mem_filter.mp hr).2, i, rfl⟩
    · rw [card_image_of_injective _ fun i i' h => by simpa using gs_injective _ h]
      simp
    · obtain ⟨i, -, rfl⟩ := mem_image.mp hx
      exact ⟨_, rfl⟩

end

section

variable {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Lemma 15.7 for one level of a tower with magic states** (eqs. (15.91)-(15.96) with two
rates). If the fault-path operators of the next level are locally bounded with the rates
`(c, ω)` and `(1 + 4 c) ^ 810 ≤ 2`, the sum of the operators whose bad set contains `T` has norm
at most the product over `T` of the rates `(10484640 c ^ 2, (1 + ω) (1 + c) ^ 17
(1 + 10484640 c ^ 2) - 1)` of the level. -/
theorem norm_sum_superset_jbad_le (lv : JLevel A R) (hg : JGood A lv)
    {Wt : Finset lv.next.B.L → E} {c ω : ℝ} (hc : 0 ≤ c) (hω : 0 ≤ ω)
    (hsmall : (1 + 4 * c) ^ 810 ≤ 2) (hW : IsLocallyBounded Wt (rate2 lv.next c ω))
    (T : Finset lv.B.L) :
    ‖∑ Φ with T ⊆ jbad lv Φ, Wt Φ‖ ≤ ∏ l ∈ T, rate2 lv (cohS * c ^ 2)
      ((1 + ω) * (1 + c) ^ 17 * (1 + cohS * c ^ 2) - 1) l := by
  set ρ := rate2 lv.next c ω with hρdef
  have hρ0 := rate2_nonneg lv.next hc hω
  have hρinr : ∀ s : (sft (fixT lv.B lv.regT)).L, ρ (Sum.inr s) = c := fun s => by
    simp only [hρdef, rate2]
    exact ite_eq_right fun ⟨r, h⟩ => Sum.inl_ne_inr h
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (1 + ω) * (1 + c) ^ 17 := ⟨_, rfl⟩
  let Enc : R → Finset lv.next.B.L := fun r => univ.image (encLoc lv r)
  let eFun : R → Finset lv.next.B.L → ℝ := fun r Φ =>
    if ∃ k : Fin 18, encLoc lv r k ∈ Φ then 1 else 0
  have hEnc : ∀ r r', r ≠ r' → Disjoint (Enc r) (Enc r') := fun r r' hne =>
    disjoint_left.mpr fun l h1 h2 => by
      obtain ⟨k, -, rfl⟩ := mem_image.mp h1
      obtain ⟨k', -, hk'⟩ := mem_image.mp h2
      exact hne (encLoc_injective lv hk').1.symm
  have hEncD : ∀ s : Finset R, (s : Set R).PairwiseDisjoint Enc :=
    fun s r _ r' _ hne => hEnc r r' hne
  have repE : ∀ r, HasRepW ρ (Enc r) (eFun r) (a - 1) := fun r =>
    ha ▸ (hasRepW_encoder lv hc hω r).1
  have repN : ∀ r, HasRepW ρ (Enc r) (fun Φ => 1 - eFun r Φ) a := fun r =>
    ha ▸ (hasRepW_encoder lv hc hω r).2
  -- the simulation part
  let T₀ : Finset lv.B.L := T.filter fun l => ¬ ∃ r, lv.wl r = l
  let RT : Finset R := univ.filter fun r => lv.wl r ∈ T
  let p' : ℝ := truncRate 810 1 c
  let Xf : Finset R → Finset lv.next.B.L → ℝ := fun U Φ =>
    if T₀ ∪ U.image lv.wl ⊆ badX (fixT lv.B lv.regT).nodup
      (Φ.preimage Sum.inr Sum.inr_injective.injOn) then 1 else 0
  have hcard : ∀ U : Finset R, #(T₀ ∪ U.image lv.wl) = #T₀ + #U := fun U => by
    rw [card_union_of_disjoint, card_image_of_injective _ hg.wlinj]
    refine disjoint_left.mpr fun l h1 h2 => ?_
    obtain ⟨r, -, rfl⟩ := mem_image.mp h2
    exact (mem_filter.mp h1).2 ⟨r, rfl⟩
  have repX : ∀ U : Finset R, HasRepW ρ (univ.map ⟨Sum.inr, Sum.inr_injective⟩) (Xf U)
      (p' ^ (#T₀ + #U)) := fun U => by
    have h1 := (wir (fixT lv.B lv.regT).nodup).hasRep_subset_bad (Le := Bool × HLoc)
      (Lg := fun _ => HLoc) hc 1 (T₀ ∪ U.image lv.wl)
    have h2 := (h1.toW (ρ := fun s => ρ (Sum.inr s)) (fun l _ => hρ0 _)
      (fun l _ => (hρinr l).le)).mono subset_rfl
      (explSum_le_truncRate hc (fun j => lv.card_exJ_le j) hsmall _)
    rw [hcard] at h2
    exact h2.comap ⟨Sum.inr, Sum.inr_injective⟩
  -- one term of the expansion over the register qubits of `T` without a faulty encoder
  let term : Finset R → Finset lv.next.B.L → ℝ := fun U Φ =>
    (∏ r ∈ RT \ U, eFun r Φ) * (∏ r ∈ U, (1 - eFun r Φ)) * Xf U Φ
  have repT : ∀ U, HasRepW ρ univ (term U) ((a - 1) ^ #(RT \ U) * a ^ #U * p' ^ (#T₀ + #U)) :=
      fun U => by
    have P1 := HasRepW.prod (RT \ U) (fun r _ => repE r) (hEncD _) hρ0
    have P2 := HasRepW.prod U (Gs := fun r Φ => 1 - eFun r Φ) (fun r _ => repN r)
      (hEncD _) hρ0
    have d12 : Disjoint ((RT \ U).biUnion Enc) (U.biUnion Enc) :=
      (disjoint_biUnion_left _ _ _).mpr fun r hr => (disjoint_biUnion_right _ _ _).mpr fun r' hr' =>
        hEnc r r' fun h => (mem_sdiff.mp hr).2 (h ▸ hr')
    have hinl : ∀ (s : Finset R) l, l ∈ s.biUnion Enc → ∃ r k, l = encLoc lv r k :=
      fun s l hl => by
        obtain ⟨r, -, hl⟩ := mem_biUnion.mp hl
        obtain ⟨k, -, rfl⟩ := mem_image.mp hl
        exact ⟨r, k, rfl⟩
    have d3 : Disjoint ((RT \ U).biUnion Enc ∪ U.biUnion Enc)
        (univ.map ⟨Sum.inr, Sum.inr_injective⟩) := disjoint_left.mpr fun l h1 h2 => by
      obtain ⟨r, k, rfl⟩ : ∃ r k, l = encLoc lv r k := by
        rcases mem_union.mp h1 with h | h
        exacts [hinl _ _ h, hinl _ _ h]
      obtain ⟨s, -, hs⟩ := mem_map.mp h2
      exact Sum.inl_ne_inr hs.symm
    exact ((P1.mul P2 d12 hρ0).mul (repX U) d3 hρ0).mono (subset_univ _)
      (le_of_eq (by rw [prod_const, prod_const]))
  -- the expansion
  have hid : ∀ Φ, (if T ⊆ jbad lv Φ then (1 : ℝ) else 0) = ∑ U ∈ RT.powerset, term U Φ :=
      fun Φ => by
    let U0 := RT.filter fun r => ¬ ∃ k, encLoc lv r k ∈ Φ
    rw [sum_eq_single_of_mem U0 (mem_powerset.mpr (filter_subset _ _))]
    · have e1 : ∏ r ∈ RT \ U0, eFun r Φ = 1 := prod_eq_one fun r hr => by
        have hk : ∃ k, encLoc lv r k ∈ Φ := by_contra fun h =>
          (mem_sdiff.mp hr).2 (mem_filter.mpr ⟨(mem_sdiff.mp hr).1, h⟩)
        exact ite_eq_left hk
      have e2 : ∏ r ∈ U0, (1 - eFun r Φ) = 1 := prod_eq_one fun r hr => by
        simp only [eFun]
        rw [ite_eq_right (mem_filter.mp hr).2, sub_zero]
      have hiff : T ⊆ jbad lv Φ ↔ T₀ ∪ U0.image lv.wl ⊆ badX (fixT lv.B lv.regT).nodup
          (Φ.preimage Sum.inr Sum.inr_injective.injOn) := by
        classical
        rw [jbad_eq lv hg Φ]
        constructor
        · intro h x hx
          rcases mem_union.mp hx with hx | hx
          · rcases mem_union.mp (h (mem_filter.mp hx).1) with h1 | h1
            · exact h1
            · obtain ⟨r, -, rfl⟩ := mem_image.mp h1
              exact absurd ⟨r, rfl⟩ (mem_filter.mp hx).2
          · obtain ⟨r, hr, rfl⟩ := mem_image.mp hx
            rcases mem_union.mp (h (mem_filter.mp (mem_filter.mp hr).1).2) with h1 | h1
            · exact h1
            · obtain ⟨r', hr', he⟩ := mem_image.mp h1
              obtain rfl := hg.wlinj he
              exact absurd (mem_filter.mp hr').2 (mem_filter.mp hr).2
        · intro h x hx
          by_cases hw : ∃ r, lv.wl r = x
          · obtain ⟨r, rfl⟩ := hw
            by_cases hk : ∃ k, encLoc lv r k ∈ Φ
            · exact mem_union_right _ (mem_image.mpr ⟨r, mem_filter.mpr ⟨mem_univ _, hk⟩, rfl⟩)
            · exact mem_union_left _ (h (mem_union_right _ (mem_image.mpr
                ⟨r, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hx⟩, hk⟩, rfl⟩)))
          · exact mem_union_left _ (h (mem_union_left _ (mem_filter.mpr ⟨hx, hw⟩)))
      simp only [term, e1, e2, one_mul, Xf]
      by_cases h : T ⊆ jbad lv Φ
      · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
      · rw [ite_eq_right h, ite_eq_right fun h' => h (hiff.mpr h')]
    · intro U hU hne
      obtain ⟨r, hr⟩ : ∃ r, (r ∈ U ∧ ∃ k, encLoc lv r k ∈ Φ) ∨
          (r ∈ RT \ U ∧ ¬ ∃ k, encLoc lv r k ∈ Φ) := by
        by_contra hc
        refine hne (ext fun r => ⟨fun hrU => mem_filter.mpr ⟨mem_powerset.mp hU hrU,
          fun hk => hc ⟨r, Or.inl ⟨hrU, hk⟩⟩⟩, fun hr0 => by_contra fun hrU => ?_⟩)
        exact hc ⟨r, Or.inr ⟨mem_sdiff.mpr ⟨(mem_filter.mp hr0).1, hrU⟩,
          (mem_filter.mp hr0).2⟩⟩
      rcases hr with ⟨hrU, hk⟩ | ⟨hrd, hk⟩
      · have h0 : ∏ r ∈ U, (1 - eFun r Φ) = 0 := prod_eq_zero hrU (by
          simp only [eFun]
          rw [ite_eq_left hk, sub_self])
        simp only [term, h0, mul_zero, zero_mul]
      · have h0 : ∏ r ∈ RT \ U, eFun r Φ = 0 := prod_eq_zero hrd (ite_eq_right hk)
        simp only [term, h0, zero_mul]
  -- the bound
  have rep := (hasRepW_sum hρ0 RT.powerset fun U _ => repT U).congr fun Φ => (hid Φ).symm
  have hn := norm_sum_smul_le_of_hasRepW hW rep
  rw [sum_ite_one_smul] at hn
  refine hn.trans ?_
  have hS := cohS_pos
  have hp'0 : 0 ≤ p' := truncRate_nonneg _ _ hc
  have hp'le : p' ≤ cohS * c ^ 2 := truncRate_le hc hsmall
  have ha1 : 1 ≤ a := ha ▸ one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith))
  clear_value p'
  have hX0 : 0 ≤ cohS * c ^ 2 := by positivity
  have hle : a * p' + (a - 1) ≤ (1 + ω) * (1 + c) ^ 17 * (1 + cohS * c ^ 2) - 1 := by
    have := mul_le_mul_of_nonneg_left hp'le (by linarith : (0 : ℝ) ≤ a)
    rw [← ha, mul_add, mul_one]
    linarith
  have h0 : 0 ≤ a * p' + (a - 1) :=
    add_nonneg (mul_nonneg (by linarith) hp'0) (by linarith)
  have hT : T = T₀ ∪ RT.image lv.wl := by
    ext x
    simp only [T₀, RT, mem_union, mem_filter, mem_image, mem_univ, true_and]
    constructor
    · intro hx
      by_cases hw : ∃ r, lv.wl r = x
      · obtain ⟨r, rfl⟩ := hw
        exact Or.inr ⟨r, hx, rfl⟩
      · exact Or.inl ⟨hx, hw⟩
    · rintro (⟨hx, -⟩ | ⟨r, hr, rfl⟩)
      exacts [hx, hr]
  have hdisj : Disjoint T₀ (RT.image lv.wl) := disjoint_left.mpr fun l h1 h2 => by
    obtain ⟨r, -, rfl⟩ := mem_image.mp h2
    exact (mem_filter.mp h1).2 ⟨r, rfl⟩
  calc ∑ U ∈ RT.powerset, (a - 1) ^ #(RT \ U) * a ^ #U * p' ^ (#T₀ + #U)
      = ∑ U ∈ RT.powerset, p' ^ #T₀ * ((a * p') ^ #U * (a - 1) ^ (#RT - #U)) :=
        sum_congr rfl fun U hU => by
          rw [card_sdiff_of_subset (mem_powerset.mp hU)]
          ring
    _ = p' ^ #T₀ * (a * p' + (a - 1)) ^ #RT := by rw [← mul_sum, sum_pow_mul_eq_add_pow]
    _ ≤ (cohS * c ^ 2) ^ #T₀ * ((1 + ω) * (1 + c) ^ 17 * (1 + cohS * c ^ 2) - 1) ^ #RT :=
        mul_le_mul (pow_le_pow_left₀ hp'0 hp'le _) (pow_le_pow_left₀ h0 hle _)
          (pow_nonneg h0 _) (pow_nonneg hX0 _)
    _ = ∏ l ∈ T, rate2 lv (cohS * c ^ 2)
          ((1 + ω) * (1 + c) ^ 17 * (1 + cohS * c ^ 2) - 1) l := by
        have e1 : ∀ l ∈ T₀, rate2 lv (cohS * c ^ 2)
            ((1 + ω) * (1 + c) ^ 17 * (1 + cohS * c ^ 2) - 1) l = cohS * c ^ 2 :=
          fun l hl => ite_eq_right (mem_filter.mp hl).2
        have e2 : ∀ r ∈ RT, rate2 lv (cohS * c ^ 2)
            ((1 + ω) * (1 + c) ^ 17 * (1 + cohS * c ^ 2) - 1) (lv.wl r) =
              (1 + ω) * (1 + c) ^ 17 * (1 + cohS * c ^ 2) - 1 :=
          fun r _ => ite_eq_left ⟨r, rfl⟩
        rw [hT, prod_union hdisj, prod_image hg.wlinj.injOn, prod_congr rfl e1,
          prod_congr rfl e2, prod_const, prod_const]

end

section

variable {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The level weights of one level are locally bounded** with the rates of the level. -/
theorem isLocallyBounded_jbad (lv : JLevel A R) (hg : JGood A lv)
    {Wt : Finset lv.next.B.L → E} {c ω : ℝ} (hc : 0 ≤ c) (hω : 0 ≤ ω)
    (hsmall : (1 + 4 * c) ^ 810 ≤ 2) (hW : IsLocallyBounded Wt (rate2 lv.next c ω)) :
    IsLocallyBounded (fun Ω : Finset lv.B.L => ∑ Φ with jbad lv Φ = Ω, Wt Φ)
      (rate2 lv (cohS * c ^ 2) ((1 + ω) * (1 + c) ^ 17 * (1 + cohS * c ^ 2) - 1)) :=
  NonMarkovianLevel.isLocallyBounded_levelWeight (bad := jbad lv) (AddMonoidHom.id E)
    (fun _ => le_rfl) (norm_sum_superset_jbad_le lv hg hc hω hsmall hW)

end

section

variable {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]

/-- **Lemma 15.7 for one level of the scheduled tower with magic states, explicit constants**:
the rates `(c, ω)` at the level `n + 1` give the rates `(a c², (1 + ω) (1 + 259274 c) - 1)` at
the level `n`, with `a = QHam.rateA`, if `a c ≤ 1`. -/
theorem isLocallyBounded_jbadW {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R]
    [DecidableEq R] (M : MagicIn A R) {E : Type u} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (Wt : Finset (jlevelW M (n + 1)).B.L → E) {c ω : ℝ} (hc : 0 ≤ c) (hω : 0 ≤ ω)
    (hac : rateA * c ≤ 1) (hW : IsLocallyBounded Wt (rate2 (jlevelW M (n + 1)) c ω)) :
    IsLocallyBounded
      (fun Ω : Finset (jlevelW M n).B.L =>
        ∑ Φ with jbadW (jlevelW M n) (jtimeW M n) Φ = Ω, Wt Φ)
      (rate2 (jlevelW M n) (rateA * c ^ 2) ((1 + ω) * (1 + 259274 * c) - 1)) := by
  have h1 := isLocallyBounded_wattr_fillW (jlevelW M n).next
    ((jlevelW M n).linjTime (jtimeW M n)) (K := fillJ) (Wt := Wt) (fun s F hF => by
      classical
      refine (card_le_card fun x hx => ?_).trans (card_fibre_lnextW_le M n s)
      exact mem_filter.mpr ⟨mem_univ _, hF x hx⟩) hc hω hW
  obtain ⟨hc₁0, hω₁, hsm, hcc, hω0, hωω⟩ := nextW_arith hc hω hac
  have h2 := isLocallyBounded_jbad (jlevelW M n) (jgood_levelW M n) hc₁0 hω₁
    (small_cohS hc₁0 hsm) h1
  have he : (fun Ω : Finset (jlevelW M n).B.L =>
      ∑ Φ with jbadW (jlevelW M n) (jtimeW M n) Φ = Ω, Wt Φ) =
      fun Ω => ∑ Ψ with jbad (jlevelW M n) Ψ = Ω, ∑ Φ with Φ.image
        (wattr (jlevelW M n).next.B.prog ((jlevelW M n).linjTime (jtimeW M n))) = Ψ, Wt Φ := by
    funext Ω
    exact sum_filter_comp_eq (fun Φ => Φ.image
      (wattr (jlevelW M n).next.B.prog ((jlevelW M n).linjTime (jtimeW M n))))
      (jbad (jlevelW M n)) Wt Ω
  rw [he]
  exact h2.mono_rate (rate2_nonneg _ (mul_nonneg cohS_pos.le (sq_nonneg _)) hω0)
    (rate2_le_rate2 _ hcc hωω)

end

section

variable {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]

/-- **The induction behind `QHam.exists_rates_jpushW`**, with the constants `a = QHam.rateA`
and `b = 259274` of one level: the rates `(c, ω)` at the level `n` give the rates
`4 N (a c) ^ (2 ^ n)` and `(1 + ω) (1 + 2 b c) (1 + 4 N (a c) ^ (2 ^ n)) - 1` in the circuit. -/
theorem isLocallyBounded_jpushW_rateA {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R]
    [DecidableEq R] (M : MagicIn A R) {E : Type u} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] :
    ∀ (n : ℕ) (Wt : Finset (jlevelW M n).B.L → E) {c ω : ℝ}, 0 ≤ c → 0 ≤ ω →
      rateA * c ≤ 1 / 4 →
      (Fintype.card (jlevelW M 0).B.L : ℝ) * (rateA * c) ^ 2 ^ n ≤ 1 / 4 →
      IsLocallyBounded Wt (rate2 (jlevelW M n) c ω) →
      IsLocallyBounded (jpushW M n Wt)
        (rate2 (jlevel0 M) (4 * (Fintype.card (jlevelW M 0).B.L : ℝ) * (rateA * c) ^ 2 ^ n)
          ((1 + ω) * (1 + 2 * 259274 * c) *
            (1 + 4 * (Fintype.card (jlevelW M 0).B.L : ℝ) * (rateA * c) ^ 2 ^ n) - 1)) := by
  have hA : rateA = 543825737170560 := rateA_eq
  intro n
  induction n with
  | zero =>
    intro Wt c ω hc hω hrc hN hW
    rw [pow_zero, pow_one] at hN ⊢
    have h := isLocallyBounded_wattr_fillW (jlevel0 M) A.rk
      (K := Fintype.card (jlevelW M 0).B.L) (Wt := Wt) (fun _ F _ => card_le_univ F) hc hω hW
    have h0 : 1 ≤ (1 + c) ^ Fintype.card (jlevelW M 0).B.L := one_le_pow₀ (by linarith)
    have h0' : 1 ≤ (1 + c) ^ (Fintype.card (jlevelW M 0).B.L + 1) := one_le_pow₀ (by linarith)
    refine h.mono_rate (rate2_nonneg _ (by linarith) (by nlinarith)) fun l => ?_
    have hN1 : 1 ≤ Fintype.card (jlevelW M 0).B.L :=
      Fintype.card_pos_iff.mpr ⟨(Sum.inl l : (jlevelW M 0).B.L)⟩
    obtain ⟨h1, h2⟩ := jpushW_base_arith hc hω (u := 2 * 259274 * c) (by positivity)
      (by rw [hA]; norm_num) hN1 hrc hN
    exact rate2_le_rate2 _ h1 h2 l
  | succ n ih =>
    intro Wt c ω hc hω hrc hN hW
    have hac : rateA * c ≤ 1 := by linarith
    have hstep := isLocallyBounded_jbadW M n Wt hc hω hac hW
    have hX : (rateA * (rateA * c ^ 2)) ^ 2 ^ n = (rateA * c) ^ 2 ^ (n + 1) := by
      rw [show rateA * (rateA * c ^ 2) = (rateA * c) ^ 2 by ring, ← pow_mul, pow_succ']
    have hrc0 : 0 ≤ rateA * c := by rw [hA]; positivity
    have hω' : 0 ≤ (1 + ω) * (1 + 259274 * c) - 1 := by nlinarith
    have h := ih _ (c := rateA * c ^ 2) (by rw [hA]; positivity) hω'
      (by rw [show rateA * (rateA * c ^ 2) = (rateA * c) ^ 2 by ring]; nlinarith)
      (by rw [hX]; exact hN) hstep
    have he : jpushW M (n + 1) Wt = jpushW M n
        (fun Ω => ∑ Φ with jbadW (jlevelW M n) (jtimeW M n) Φ = Ω, Wt Φ) := by
      funext Ω
      exact sum_filter_comp_eq (jbadW (jlevelW M n) (jtimeW M n)) (jbadToW M n) Wt Ω
    rw [he]
    rw [hX] at h
    have hY : 0 ≤ 4 * (Fintype.card (jlevelW M 0).B.L : ℝ) * (rateA * c) ^ 2 ^ (n + 1) := by
      positivity
    refine h.mono_rate (rate2_nonneg _ hY (by
      have : 0 ≤ (1 + 2 * 259274 * (rateA * c ^ 2)) := by rw [hA]; positivity
      have : 0 ≤ (1 + ((1 + ω) * (1 + 259274 * c) - 1)) := by linarith
      have : 1 ≤ (1 + ((1 + ω) * (1 + 259274 * c) - 1)) *
          (1 + 2 * 259274 * (rateA * c ^ 2)) := by
        refine one_le_mul_of_one_le_of_one_le (by linarith) ?_
        have : 0 ≤ rateA * c ^ 2 := by rw [hA]; positivity
        linarith
      nlinarith)) (rate2_le_rate2 _ le_rfl ?_)
    exact jpushW_step_arith hc hω (by norm_num) hY (by linarith)
      (by rw [hA] at hrc; nlinarith)

end

section

variable {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]

/-- **Lemma 15.7 for the scheduled tower with magic states, concatenated.** There are constants
`a, b ≥ 1` such that, in every tower with `N` locations at the level `0` with its waits, if the
fault-path operators of the level `n` are locally bounded with the rates `c` and `ω ≤ 1`,
`a c ≤ 1` and `N (a c) ^ (2 ^ n) ≤ 1`, the operators grouped by their bad set in the circuit
are locally bounded with the rate `N (a c) ^ (2 ^ n)` at the ordinary locations and
`b (ω + c + N (a c) ^ (2 ^ n))` at the first locations on the register qubits. -/
theorem exists_rates_jpushW : ∃ a b : ℝ, 1 ≤ a ∧ 1 ≤ b ∧
    ∀ {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R] (M : MagicIn A R)
      {E : Type u} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ)
      (Wt : Finset (jlevelW M n).B.L → E) {c ω : ℝ}, 0 ≤ c → 0 ≤ ω → ω ≤ 1 → a * c ≤ 1 →
      (Fintype.card (jlevelW M 0).B.L : ℝ) * (a * c) ^ 2 ^ n ≤ 1 →
      IsLocallyBounded Wt (rate2 (jlevelW M n) c ω) →
      IsLocallyBounded (jpushW M n Wt)
        (rate2 (jlevel0 M) ((Fintype.card (jlevelW M 0).B.L : ℝ) * (a * c) ^ 2 ^ n)
          (b * (ω + c + (Fintype.card (jlevelW M 0).B.L : ℝ) * (a * c) ^ 2 ^ n))) := by
  have hA : rateA = 543825737170560 := rateA_eq
  refine ⟨16 * rateA, 1037096, by rw [hA]; norm_num, by norm_num, ?_⟩
  intro Out A R _ _ M E _ _ n Wt c ω hc hω hω1 hac hN hW
  set N : ℝ := (Fintype.card (jlevelW M 0).B.L : ℝ) with hNdef
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hx0 : 0 ≤ rateA * c := by rw [hA]; positivity
  have h16 : (16 : ℝ) ≤ 16 ^ 2 ^ n := le_self_pow₀ (by norm_num) (by positivity)
  have hkey : 16 * (N * (rateA * c) ^ 2 ^ n) ≤ N * (16 * rateA * c) ^ 2 ^ n := by
    have e : (16 * rateA * c) ^ 2 ^ n = 16 ^ 2 ^ n * (rateA * c) ^ 2 ^ n := by
      rw [mul_assoc, mul_pow]
    rw [e]
    have : 0 ≤ N * (rateA * c) ^ 2 ^ n := by positivity
    nlinarith
  have hy : N * (rateA * c) ^ 2 ^ n ≤ 1 / 16 := by linarith
  have h := isLocallyBounded_jpushW_rateA M n Wt hc hω (by linarith) (by linarith) hW
  have hy0 : 0 ≤ 4 * N * (rateA * c) ^ 2 ^ n := by positivity
  have hu0 : 0 ≤ 2 * 259274 * c := by positivity
  have hu1 : 2 * 259274 * c ≤ 1 := by rw [hA] at hac; linarith
  refine h.mono_rate (rate2_nonneg _ hy0 (by
    have : 1 ≤ (1 + ω) * (1 + 2 * 259274 * c) :=
      one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    nlinarith)) (rate2_le_rate2 _ (by linarith) ?_)
  set u := 2 * 259274 * c with hu
  set y := 4 * N * (rateA * c) ^ 2 ^ n with hydef
  have e : (1 + ω) * (1 + u) * (1 + y) - 1 = ω + u + y + ω * u + ω * y + u * y + ω * u * y := by
    ring
  have hy1 : y ≤ 1 := by rw [hydef]; linarith
  have h1 : ω * u ≤ u := mul_le_of_le_one_left hu0 hω1
  have h2 : ω * y ≤ y := mul_le_of_le_one_left hy0 hω1
  have h3 : u * y ≤ y := mul_le_of_le_one_left hy0 hu1
  have h4 : ω * u * y ≤ y := by
    have : ω * u ≤ 1 := by nlinarith
    exact mul_le_of_le_one_left hy0 this
  rw [e]
  linarith

end

section

variable {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped Classical in
/-- **The Hamiltonian model with feed-forward of a scheduled level filled with waits.** Let a
level filled with waits along a schedule `τ` be good, with the rank of the owner of a location a
monotone function of its time step. For any continuous self-adjoint Hamiltonian `HB` of the bath
and any continuous self-adjoint coupling `g q` of each qubit `q` to the bath of norm at most
`η`, there is a Hamiltonian model with feed-forward of the filled level with its schedule, the
bath `HB`, coupling terms of norm at most `η`, at most two of them at every location, whose sum
at every time is the sum of the `g q` over the qubits on which a location acts during the
step. -/
theorem exists_ffHamModel_fillW (lv : JLevel A R) (τ : lv.B.L → ℕ) (hg : JGood A (lv.fillW τ))
    (hτ : IsSched lv.B.prog τ)
    (hrk : ∀ l l' : (lv.fillW τ).B.L, A.rk ((lv.fillW τ).own l) < A.rk ((lv.fillW τ).own l') →
      wtime lv.B.prog τ l < wtime lv.B.prog τ l')
    {σ : Matrix (R → F2) (R → F2) ℂ} (hσ : IsDensity σ)
    (HB : ℝ → CoherentTower.Op (Cfg (lv.fillW τ).B.L (lv.fillW τ).B.Q) H)
    (hB : ∀ s, IsSelfAdjoint (HB s))
    (hBm : ∀ s, HB s ∈ qloc (lv.fillW τ).B.L H (∅ : Finset (lv.fillW τ).B.Q))
    (hBc : Continuous HB)
    (g : (lv.fillW τ).B.Q → ℝ → CoherentTower.Op (Cfg (lv.fillW τ).B.L (lv.fillW τ).B.Q) H)
    (hgs : ∀ q s, IsSelfAdjoint (g q s)) (hgm : ∀ q s, g q s ∈ qloc (lv.fillW τ).B.L H {q})
    (hgc : ∀ q, Continuous (g q)) {η : ℝ} (hη : 0 ≤ η) (hgη : ∀ q s, ‖g q s‖ ≤ η) :
    ∃ Mh : FFHamModel ((lv.fillW τ).toI σ) H (Fintype.card (lv.fillW τ).B.Q - 1),
      Mh.steps = wsteps τ ∧ Mh.time = wtime lv.B.prog τ ∧ Mh.HB = HB ∧
      (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB a s‖ ≤ η) ∧
      (∀ l, locCount Mh.cloc Mh.steps (some l) ≤ 2) ∧
      ∀ j < Mh.steps, ∀ s ∈ Set.Ico (0 : ℝ) 1, ∑ a, Mh.hSB a (j + s) =
        ∑ q with Busy (lv.fillW τ).B.prog (wtime lv.B.prog τ) j q, g q (j + s) := by
  obtain ⟨M₀, hst, htime, hHB, hη', hcount, hsum⟩ :=
    exists_hamModel_wfill lv.B τ hτ HB hB hBm hBc g hgs hgm hgc hη hgη
  obtain ⟨M, h1, h2, h3, h4, h5⟩ := exists_ffHamModel_of_hamModel (hg.igood hσ) M₀
    (fun l l' h => by rw [htime]; exact hrk l l' h)
  refine ⟨M, h1.trans hst, h2.trans htime, h3.trans hHB, ?_, ?_, ?_⟩
  · rw [h1, h4]
    exact hη'
  · rw [h1, h5]
    exact hcount
  · rw [h1, h4]
    exact hsum

end

section

variable {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped Classical in
/-- **The Hamiltonian model of Definition 15.2 on the scheduled tower with magic states.** For
any continuous self-adjoint Hamiltonian `HB` of the bath and any continuous self-adjoint
coupling `g q` of each qubit `q` to the bath of norm at most `η`, there is a Hamiltonian model
with feed-forward of the level `n` with its constructed schedule and the bath `HB`, with
coupling terms of norm at most `η`, at most two of them at every location, whose sum at every
time is the sum of the `g q` over the qubits that are alive during the step: every qubit
between its first and its last location is coupled to the bath at all times. -/
theorem exists_ffHamModelW (M : MagicIn A R) {σ : Matrix (R → F2) (R → F2) ℂ}
    (hσ : IsDensity σ) (n : ℕ)
    (HB : ℝ → CoherentTower.Op (Cfg (jlevelW M n).B.L (jlevelW M n).B.Q) H)
    (hB : ∀ s, IsSelfAdjoint (HB s))
    (hBm : ∀ s, HB s ∈ qloc (jlevelW M n).B.L H (∅ : Finset (jlevelW M n).B.Q))
    (hBc : Continuous HB)
    (g : (jlevelW M n).B.Q → ℝ → CoherentTower.Op (Cfg (jlevelW M n).B.L (jlevelW M n).B.Q) H)
    (hgs : ∀ q s, IsSelfAdjoint (g q s)) (hgm : ∀ q s, g q s ∈ qloc (jlevelW M n).B.L H {q})
    (hgc : ∀ q, Continuous (g q)) {η : ℝ} (hη : 0 ≤ η) (hgη : ∀ q s, ‖g q s‖ ≤ η) :
    ∃ Mh : FFHamModel ((jlevelW M n).toI σ) H (Fintype.card (jlevelW M n).B.Q - 1),
      Mh.time = jtimeW M n ∧ Mh.HB = HB ∧
      (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB a s‖ ≤ η) ∧
      (∀ l, locCount Mh.cloc Mh.steps (some l) ≤ 2) ∧
      ∀ j < Mh.steps, ∀ s ∈ Set.Ico (0 : ℝ) 1, ∑ a, Mh.hSB a (j + s) =
        ∑ q with Alive (jlevelW M n).B.prog (jtimeW M n) j q, g q (j + s) := by
  have h : ∃ Mh : FFHamModel ((jlevelW M n).toI σ) H (Fintype.card (jlevelW M n).B.Q - 1),
      Mh.time = jtimeW M n ∧ Mh.HB = HB ∧
      (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB a s‖ ≤ η) ∧
      (∀ l, locCount Mh.cloc Mh.steps (some l) ≤ 2) ∧
      ∀ j < Mh.steps, ∀ s ∈ Set.Ico (0 : ℝ) 1, ∑ a, Mh.hSB a (j + s) =
        ∑ q with Busy (jlevelW M n).B.prog (jtimeW M n) j q, g q (j + s) := by
    cases n with
    | zero =>
      exact (exists_ffHamModel_fillW (jlevel0 M) A.rk (jgood_levelW M 0)
        M.sched (rank_jtimeW M 0) hσ HB hB hBm hBc g hgs hgm hgc hη hgη).imp
        fun _ h => h.2
    | succ n =>
      exact (exists_ffHamModel_fillW (jlevelW M n).next ((jlevelW M n).linjTime (jtimeW M n))
        (jgood_levelW M (n + 1)) (isSched_linjTime M n) (rank_jtimeW M (n + 1)) hσ HB hB hBm hBc
        g hgs hgm hgc hη hgη).imp fun _ h => h.2
  obtain ⟨Mh, h1, h2, h3, h4, h5⟩ := h
  refine ⟨Mh, h1, h2, h3, h4, fun j hj s hs => (h5 j hj s hs).trans ?_⟩
  refine sum_congr (filter_congr fun q _ => ⟨fun ⟨x, hx, hxj, hq⟩ => ?_, fun ha =>
    isFull_jtimeW M n j q ha⟩) fun _ _ => rfl
  exact ⟨⟨x, hx, hq, hxj.le⟩, ⟨x, hx, hq, hxj.ge⟩⟩

end

end LateMagic
