/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Univ157Levels
import FTQCLean.FT.Hamiltonian.Univ157Family
import FTQCLean.FT.Hamiltonian.Levels157Family

/-!
# One decoder for a level with feed-forward

A level of the tower of a universal circuit has one Clifford circuit for every logical record `κ`,
and the simulation has one decoder for every `κ` (`QHam.exists_towerSliceDecoder`). This file
glues them. The decoder with feed-forward for a controller `g` applies, at a configuration `y` of
the circuit, the decoder of the record `g κ`, `κ` the logical record read from `y`. It is an
isometry, because the decoder of `g κ` maps the configurations of the simulation with the logical
record `κ` to configurations of the circuit with the logical record `κ` and the others to others:
the logical record of `g`-controlled levels is the unique fixed point of the readout
(`MTower.ILevel.roK_eq_iff`). The family decoded record by record does not depend on `g`, and its
operators with feed-forward are the decoded operators with feed-forward.

## Main definitions

* `QHam.sigD`: a decoder with its junk in one summand of a sum of junk spaces.
* `QHam.glueD`: the decoder glued along a function of the decoded configuration.
* `QHam.IsFFDecoder`: a decoder for every logical record, compatible with the logical readout.
* `QHam.ctrlD`: the decoder with feed-forward for a controller.
* `QHam.IsFFDecoder.fam`: the decoded family of fault-path operators.

## Main statements

* `QHam.IsRegDecoder.sigD`: decoders of all records may be taken with the same junk.
* `QHam.isRecDecoder_glueD`: the glued decoder is an isometry that maps the record to the record.
* `QHam.IsFFDecoder.isRecDecoder_ctrl`: **the decoder with feed-forward is an isometry that maps
  the logical record to the logical record**, for every causal controller.
* `QHam.IsFFDecoder.ffFam_fam`: the operators with feed-forward of the decoded family.
* `QHam.IsFFDecoder.fam_mem`: the decoded operators perform the circuit of every record ideally
  outside the bad locations.
* `QHam.IsFFDecoder.sum_ffFam_fam`, `QHam.IsFFDecoder.norm_sum_ffFam_fam`,
  `QHam.IsFFDecoder.outDistQ_sum_ffFam_fam`: the total operator, its norm and the distribution of
  the logical record.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (p. 312), eqs. (15.59)-(15.67); Section 13.2 for corrections that depend on measurement
outcomes.
-/

open Matrix Finset

namespace QHam

open QCoh QRead CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower QFF MInj

/-! ### Decoders with a sum of junk spaces -/

section Junk

variable {X Y K : Type} [Fintype X] [Fintype Y] [Fintype K] [DecidableEq K] {J : K → Type}
  [∀ κ, Fintype (J κ)]

/-- The decoder of the label `κ`, with its junk in the summand `κ` of the sum of the junk
spaces. -/
def sigD (D : ∀ κ, (X → ℂ) →ₗ[ℂ] (Y × J κ → ℂ)) (κ : K) :
    (X → ℂ) →ₗ[ℂ] (Y × (Σ κ, J κ) → ℂ) where
  toFun ξ q := if q.2.1 = κ then D q.2.1 ξ (q.1, q.2.2) else 0
  map_add' ξ ξ' := by
    funext q
    change (if q.2.1 = κ then D q.2.1 (ξ + ξ') (q.1, q.2.2) else 0) =
      (if q.2.1 = κ then D q.2.1 ξ (q.1, q.2.2) else 0) +
        if q.2.1 = κ then D q.2.1 ξ' (q.1, q.2.2) else 0
    split_ifs
    · rw [map_add]
      rfl
    · exact (add_zero 0).symm
  map_smul' c ξ := by
    funext q
    change (if q.2.1 = κ then D q.2.1 (c • ξ) (q.1, q.2.2) else 0) =
      c * if q.2.1 = κ then D q.2.1 ξ (q.1, q.2.2) else 0
    split_ifs
    · rw [map_smul]
      rfl
    · exact (mul_zero c).symm

omit [Fintype X] [Fintype Y] [Fintype K] [∀ κ, Fintype (J κ)] in
theorem sigD_apply (D : ∀ κ, (X → ℂ) →ₗ[ℂ] (Y × J κ → ℂ)) (κ : K) (ξ : X → ℂ) (y : Y)
    (s : Σ κ, J κ) : sigD D κ ξ (y, s) = if s.1 = κ then D s.1 ξ (y, s.2) else 0 :=
  rfl

/-- The decoder with its junk in a summand preserves the inner product. -/
theorem sigD_inner (D : ∀ κ, (X → ℂ) →ₗ[ℂ] (Y × J κ → ℂ)) (κ : K)
    (hD : ∀ ξ ξ' : X → ℂ, ∑ q, star (D κ ξ q) * D κ ξ' q = ∑ p, star (ξ p) * ξ' p)
    (ξ ξ' : X → ℂ) :
    ∑ q, star (sigD D κ ξ q) * sigD D κ ξ' q = ∑ p, star (ξ p) * ξ' p := by
  rw [← hD ξ ξ', Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_sigma, Fintype.sum_eq_single κ fun κ' h => ?_]
  · refine sum_congr rfl fun j _ => ?_
    rw [sigD_apply, sigD_apply]
    simp
  · refine sum_eq_zero fun j _ => ?_
    rw [sigD_apply, sigD_apply]
    simp [h]

end Junk

/-- **A decoder of a circuit with its junk in one summand** of a sum of junk spaces. -/
theorem IsRegDecoder.sigD {K Out V : Type} [Fintype K] [DecidableEq K] {F E : STower.Circuit Out}
    {inF : V → (F.Q → F2) → ℂ} {inE : V → (E.Q → F2) → ℂ} {bad : Finset F.L → Finset E.L}
    {dr : (F.L → Bool) → E.L → Bool} {J : K → Type} [∀ κ, Fintype (J κ)]
    {D : ∀ κ, (Cfg F.L F.Q → ℂ) →ₗ[ℂ] (Cfg E.L E.Q × J κ → ℂ)} (κ : K)
    (h : IsRegDecoder F E inF inE bad dr (J κ) (D κ)) :
    IsRegDecoder F E inF inE bad dr (Σ κ, J κ) (QHam.sigD D κ) where
  isRec := by
    refine ⟨sigD_inner D κ h.isRec.1, fun p q hq => ?_⟩
    obtain ⟨y, κ', j⟩ := q
    rw [sigD_apply] at hq
    by_cases hκ : κ' = κ
    · subst hκ
      exact h.isRec.2 p (y, j) fun h0 => hq (by simp [h0])
    · exact absurd (ite_eq_right hκ) hq
  mem φ Φ ξ hξ := by
    rintro ⟨κ', j⟩
    by_cases hκ : κ' = κ
    · subst hκ
      have e : (fun y => QHam.sigD D κ' ξ (y, ⟨κ', j⟩)) = fun y => D κ' ξ (y, j) :=
        funext fun y => ite_eq_left rfl
      rw [e]
      exact h.mem φ Φ ξ hξ j
    · have e : (fun y => QHam.sigD D κ ξ (y, ⟨κ', j⟩)) = 0 := funext fun y => ite_eq_right hκ
      rw [e]
      exact zero_mem _

/-! ### Gluing along the decoded configuration -/

section Glue

variable {X Y K J : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Fintype K] [DecidableEq K]
  [Fintype J]

/-- **The decoder glued along a function of the decoded configuration**: at the configuration `y`
it is the decoder of the label `s y`. -/
def glueD (D : K → ((X → ℂ) →ₗ[ℂ] (Y × J → ℂ))) (s : Y → K) : (X → ℂ) →ₗ[ℂ] (Y × J → ℂ) :=
  LinearMap.pi fun q => LinearMap.proj q ∘ₗ D (s q.1)

omit [Fintype X] [DecidableEq X] [Fintype Y] [Fintype K] [DecidableEq K] [Fintype J] in
theorem glueD_apply (D : K → ((X → ℂ) →ₗ[ℂ] (Y × J → ℂ))) (s : Y → K) (ξ : X → ℂ) (q : Y × J) :
    glueD D s ξ q = D (s q.1) ξ q :=
  rfl

variable {D : K → ((X → ℂ) →ₗ[ℂ] (Y × J → ℂ))} {g : K → K} {f' : X → K} {f : Y → K}

omit [Fintype X] [Fintype Y] [Fintype K] [Fintype J] in
/-- If the decoder of the label `g μ` maps the configurations with the record `μ` to those with
the record `μ` and the others to others, its values at the configurations with the record `μ`
depend on the values at the configurations with the record `μ` only. -/
theorem dec_eq_restrict [Finite X]
    (h : ∀ μ p q, D (g μ) (Pi.single p 1) q ≠ 0 → (f' p = μ ↔ f q.1 = μ))
    (ξ : X → ℂ) (q : Y × J) (μ : K) (hq : f q.1 = μ) :
    D (g μ) ξ q = D (g μ) (fun p => if f' p = μ then ξ p else 0) q := by
  cases nonempty_fintype X
  rw [map_eq_sum_smul_single (D (g μ)) ξ, map_eq_sum_smul_single (D (g μ)) fun p => _,
    Finset.sum_apply, Finset.sum_apply]
  refine sum_congr rfl fun p _ => ?_
  rw [Pi.smul_apply, Pi.smul_apply]
  by_cases hp : f' p = μ
  · rw [ite_eq_left hp]
  · have h0 : D (g μ) (Pi.single p 1) q = 0 := by
      by_contra h1
      exact hp ((h μ p q h1).mpr hq)
    rw [h0, smul_zero, smul_zero]

omit [Fintype X] [Fintype Y] [Fintype K] [Fintype J] in
/-- The same at the configurations with another record. -/
theorem dec_restrict_eq_zero [Finite X]
    (h : ∀ μ p q, D (g μ) (Pi.single p 1) q ≠ 0 → (f' p = μ ↔ f q.1 = μ))
    (ξ : X → ℂ) (q : Y × J) (μ : K) (hq : f q.1 ≠ μ) :
    D (g μ) (fun p => if f' p = μ then ξ p else 0) q = 0 := by
  cases nonempty_fintype X
  rw [map_eq_sum_smul_single (D (g μ)) fun p => _, Finset.sum_apply]
  refine sum_eq_zero fun p _ => ?_
  rw [Pi.smul_apply]
  by_cases hp : f' p = μ
  · have h0 : D (g μ) (Pi.single p 1) q = 0 := by
      by_contra h1
      exact hq ((h μ p q h1).mp hp)
    rw [h0, smul_zero]
  · rw [ite_eq_right hp, zero_smul]

omit [Fintype K] [DecidableEq K] in
/-- **The glued decoder preserves the inner product.** -/
theorem glueD_inner [Finite K] (hD : ∀ κ (ξ ξ' : X → ℂ),
      ∑ q, star (D κ ξ q) * D κ ξ' q = ∑ p, star (ξ p) * ξ' p)
    (h : ∀ μ p q, D (g μ) (Pi.single p 1) q ≠ 0 → (f' p = μ ↔ f q.1 = μ)) (ξ ξ' : X → ℂ) :
    ∑ q, star (glueD D (fun y => g (f y)) ξ q) * glueD D (fun y => g (f y)) ξ' q =
      ∑ p, star (ξ p) * ξ' p := by
  classical
  cases nonempty_fintype K
  rw [← sum_fiberwise univ (fun q : Y × J => f q.1), ← sum_fiberwise univ f']
  refine sum_congr rfl fun μ _ => ?_
  have h1 : ∑ p with f' p = μ, star (ξ p) * ξ' p =
      ∑ p, star ((fun p => if f' p = μ then ξ p else 0) p) *
        (fun p => if f' p = μ then ξ' p else 0) p := by
    rw [sum_filter]
    refine sum_congr rfl fun p _ => ?_
    by_cases hp : f' p = μ <;> simp [hp]
  rw [h1, ← hD (g μ), sum_filter]
  refine sum_congr rfl fun q _ => ?_
  by_cases hq : f q.1 = μ
  · rw [ite_eq_left hq, glueD_apply, glueD_apply, hq, dec_eq_restrict h ξ q μ hq,
      dec_eq_restrict h ξ' q μ hq]
  · rw [ite_eq_right hq, dec_restrict_eq_zero h ξ q μ hq, star_zero, zero_mul]

omit [Fintype K] [DecidableEq K] in
/-- **The glued decoder maps the record `f'` to the record `f`.** -/
theorem isRecDecoder_glueD [Finite K] (hD : ∀ κ (ξ ξ' : X → ℂ),
      ∑ q, star (D κ ξ q) * D κ ξ' q = ∑ p, star (ξ p) * ξ' p)
    (h : ∀ μ p q, D (g μ) (Pi.single p 1) q ≠ 0 → (f' p = μ ↔ f q.1 = μ)) :
    IsRecDecoder f' f (glueD D fun y => g (f y)) :=
  ⟨glueD_inner hD h, fun p q hq => ((h (f q.1) p q hq).mpr rfl).symm⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

omit [Fintype Y] [Fintype K] [DecidableEq K] [Fintype J] in
/-- **The glued decoder on states with a bath**: at the configuration `y` it is the decoder of the
label `g (f y)` applied to any state with the same values at the configurations with the record
`f y`. -/
theorem liftH_glueD (h : ∀ μ p q, D (g μ) (Pi.single p 1) q ≠ 0 → (f' p = μ ↔ f q.1 = μ))
    (Ψ : StateSp X H) (q : Y × J) {Ψ' : StateSp X H} (hΨ : ∀ p, f' p = f q.1 → Ψ p = Ψ' p) :
    liftH (glueD D fun y => g (f y)) Ψ q = liftH (D (g (f q.1))) Ψ' q := by
  rw [liftH_apply, liftH_apply]
  refine sum_congr rfl fun p _ => ?_
  rw [glueD_apply]
  by_cases hp : f' p = f q.1
  · rw [hΨ p hp]
  · have h0 : D (g (f q.1)) (Pi.single p 1) q = 0 := by
      by_contra h1
      exact hp ((h (f q.1) p q h1).mpr rfl)
    rw [h0, zero_smul, zero_smul]

end Glue

/-! ### The decoder on fault runs with a bath -/

section Bath

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {Out : Type}

/-- A combination of fault runs from the state `x`, tensored with a bath vector, is a combination
of products of fault runs and bath vectors. -/
theorem tensV_mem_runSpanF (D : STower.Circuit Out) (Φ : Finset D.L) {x : (D.Q → F2) → ℂ}
    {ξ : Cfg D.L D.Q → ℂ} (hξ : ξ ∈ runR D Φ x) (h : H) :
    tensV ξ h ∈ runSpanF (H := H) D Φ (cfgOf x) D.prog := by
  induction hξ using Submodule.span_induction with
  | mem ξ hξ => exact Submodule.subset_span ⟨ξ, hξ, h, rfl⟩
  | zero =>
    have e : tensV (0 : Cfg D.L D.Q → ℂ) h = 0 := by
      ext p
      simp [tensV_apply]
    rw [e]
    exact zero_mem _
  | add ξ ξ' _ _ h1 h2 =>
    have e : tensV (ξ + ξ') h = tensV ξ h + tensV ξ' h := by
      ext p
      simp [tensV_apply, add_smul]
    rw [e]
    exact add_mem h1 h2
  | smul c ξ _ h1 =>
    have e : tensV (c • ξ) h = c • tensV ξ h := by
      ext p
      simp [tensV_apply, mul_smul]
    rw [e]
    exact Submodule.smul_mem _ c h1

/-- **The decoder on fault runs with a bath** (Lemma 15.7, eq. (15.63), for a circuit with a
register): it maps the fault runs on `Φ` with a bath to combinations of fault runs on `bad Φ` with
the new bath. -/
theorem IsRegDecoder.decI_mem_runSpanF {V : Type} {F E : STower.Circuit Out}
    {inF : V → (F.Q → F2) → ℂ} {inE : V → (E.Q → F2) → ℂ} {bad : Finset F.L → Finset E.L}
    {dr : (F.L → Bool) → E.L → Bool} {J : Type} [Fintype J]
    {Dec : (Cfg F.L F.Q → ℂ) →ₗ[ℂ] (Cfg E.L E.Q × J → ℂ)}
    (hDec : IsRegDecoder F E inF inE bad dr J Dec) {φ : V} {Φ : Finset F.L}
    {Ψ : StateSp (Cfg F.L F.Q) H} (hΨ : Ψ ∈ runSpanF (H := H) F Φ (cfgOf (inF φ)) F.prog) :
    decI Dec hDec.isRec.1 Ψ ∈
      runSpanF (H := StateSp J H) E (bad Φ) (cfgOf (inE φ)) E.prog := by
  classical
  refine (Submodule.span_le (p := (runSpanF (H := StateSp J H) E (bad Φ) (cfgOf (inE φ))
    E.prog).comap (decI Dec hDec.isRec.1).toLinearMap)).mpr ?_ hΨ
  rintro _ ⟨ξ, hξ, h, rfl⟩
  change decH Dec (tensV ξ h) ∈ runSpanF (H := StateSp J H) E (bad Φ) (cfgOf (inE φ)) E.prog
  rw [decH_tensV]
  exact Submodule.sum_mem _ fun j _ =>
    tensV_mem_runSpanF E (bad Φ) (hDec.mem φ Φ ξ (Submodule.subset_span hξ) j) _

end Bath

/-! ### Levels with feed-forward -/

section Level

variable {Out V : Type} {A : FCircuit Out}

/-- **A decoder of the level `lv'` to the level `lv` with feed-forward** (Gottesman, Lemma 15.7 for
circuits whose gates depend on the record): for every logical record `κ` a decoder of the circuit
of `κ`, with one junk space and with bad locations that do not depend on `κ`, such that the
readout of `κ` is that of the decoded record. -/
structure IsFFDecoder (lv' lv : ILevel A) (inF : V → (lv'.B.Q → F2) → ℂ)
    (inE : V → (lv.B.Q → F2) → ℂ) (bad : Finset lv'.B.L → Finset lv.B.L)
    (dr : (A.C.L → Bool) → (lv'.B.L → Bool) → lv.B.L → Bool) (J : Type) [Fintype J]
    (Dec : (A.C.L → Bool) →
      ((Cfg lv'.B.L lv'.B.Q → ℂ) →ₗ[ℂ] (Cfg lv.B.L lv.B.Q × J → ℂ))) : Prop where
  /-- The decoder of the record `κ` decodes the circuit of `κ`. -/
  slice : ∀ κ, IsRegDecoder (lv'.slice κ) (lv.slice κ) inF inE bad (dr κ) J (Dec κ)
  /-- The logical record is that of the decoded record. -/
  roK : ∀ κ r, lv'.roK κ r = lv.roK κ (dr κ r)

variable {lv' lv : ILevel A} {inF : V → (lv'.B.Q → F2) → ℂ} {inE : V → (lv.B.Q → F2) → ℂ}
  {bad : Finset lv'.B.L → Finset lv.B.L}
  {dr : (A.C.L → Bool) → (lv'.B.L → Bool) → lv.B.L → Bool} {J : Type} [Fintype J]
  {Dec : (A.C.L → Bool) → ((Cfg lv'.B.L lv'.B.Q → ℂ) →ₗ[ℂ] (Cfg lv.B.L lv.B.Q × J → ℂ))}

/-- **The decoder with feed-forward** for the controller that reads the logical record through
`g`: at a configuration of `lv` with the logical record `κ` it is the decoder of `g κ`. It does not
depend on fault paths or states. -/
noncomputable def ctrlD (lv : ILevel A) {X : Type}
    (Dec : (A.C.L → Bool) → ((X → ℂ) →ₗ[ℂ] (Cfg lv.B.L lv.B.Q × J → ℂ)))
    (g : (A.C.L → Bool) → A.C.L → Bool) : (X → ℂ) →ₗ[ℂ] (Cfg lv.B.L lv.B.Q × J → ℂ) :=
  glueD Dec fun y => g ((lv.withCtrl g).dec (regRec lv.B.prog y.1))

namespace IsFFDecoder

/-- **The decoder of `g μ` relates the configurations with the logical record `μ`** of the two
levels, if both are controlled through the causal map `g`: the logical record is the unique
fixed point of the readout. -/
theorem dec_iff (hD : IsFFDecoder lv' lv inF inE bad dr J Dec) (hg' : IGood A lv')
    (hg : IGood A lv) {g : (A.C.L → Bool) → A.C.L → Bool} (hc : IsCausalMap A g)
    (μ : A.C.L → Bool) (p : Cfg lv'.B.L lv'.B.Q) (q : Cfg lv.B.L lv.B.Q × J)
    (hq : Dec (g μ) (Pi.single p 1) q ≠ 0) :
    (lv'.withCtrl g).dec (regRec lv'.B.prog p.1) = μ ↔
      (lv.withCtrl g).dec (regRec lv.B.prog q.1.1) = μ := by
  have e : regRec lv.B.prog q.1.1 = dr (g μ) (regRec lv'.B.prog p.1) :=
    (hD.slice (g μ)).isRec.2 p q hq
  have e2 : lv'.roK (g μ) (regRec lv'.B.prog p.1) = lv.roK (g μ) (regRec lv.B.prog q.1.1) :=
    (hD.roK _ _).trans (congrArg (lv.roK (g μ)) e.symm)
  have h1 := ILevel.roK_eq_iff (igood_withCtrl hg' hc) (regRec lv'.B.prog p.1) μ
  have h2 := ILevel.roK_eq_iff (igood_withCtrl hg hc) (regRec lv.B.prog q.1.1) μ
  exact eq_comm.trans (h1.symm.trans ((Eq.congr_left e2).trans (h2.trans eq_comm)))

/-- **The decoder with feed-forward is an isometry that maps the logical record to the logical
record** (Gottesman, Lemma 15.7), for every causal controller. -/
theorem isRecDecoder_ctrl (hD : IsFFDecoder lv' lv inF inE bad dr J Dec) (hg' : IGood A lv')
    (hg : IGood A lv) {g : (A.C.L → Bool) → A.C.L → Bool} (hc : IsCausalMap A g) :
    IsRecDecoder (fun p : Cfg lv'.B.L lv'.B.Q => (lv'.withCtrl g).dec (regRec lv'.B.prog p.1))
      (fun y : Cfg lv.B.L lv.B.Q => (lv.withCtrl g).dec (regRec lv.B.prog y.1))
      (ctrlD lv Dec g) :=
  isRecDecoder_glueD (fun κ => (hD.slice κ).isRec.1) (hD.dec_iff hg' hg hc)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {H₀ : Type*} [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]

/-- **The decoded family** (Gottesman, eq. (15.67)), record by record: the operator of the record
`κ` at `Ω` is the decoder of `κ` after the sum of the operators `W κ Φ` with `bad Φ = Ω`. The junk
is a part of the new bath. -/
noncomputable def fam (hD : IsFFDecoder lv' lv inF inE bad dr J Dec)
    (W : (A.C.L → Bool) → Finset lv'.B.L → H₀ →L[ℂ] StateSp (Cfg lv'.B.L lv'.B.Q) H)
    (κ : A.C.L → Bool) (Ω : Finset lv.B.L) :
    H₀ →L[ℂ] StateSp (Cfg lv.B.L lv.B.Q) (StateSp J H) :=
  (decI (Dec κ) (hD.slice κ).isRec.1).toContinuousLinearMap ∘L ∑ Φ with bad Φ = Ω, W κ Φ

/-- **The decoded operators perform the circuit of every record ideally outside the bad
locations** (Lemma 15.7, eq. (15.63)). -/
theorem fam_mem (hD : IsFFDecoder lv' lv inF inE bad dr J Dec) {φ : V}
    {W : (A.C.L → Bool) → Finset lv'.B.L → H₀ →L[ℂ] StateSp (Cfg lv'.B.L lv'.B.Q) H}
    (hW : ∀ κ Φ h₀,
      W κ Φ h₀ ∈ runSpanF (H := H) (lv'.slice κ) Φ (cfgOf (inF φ)) lv'.B.prog)
    (κ : A.C.L → Bool) (Ω : Finset lv.B.L) (h₀ : H₀) :
    hD.fam W κ Ω h₀ ∈
      runSpanF (H := StateSp J H) (lv.slice κ) Ω (cfgOf (inE φ)) lv.B.prog := by
  rw [fam, ContinuousLinearMap.comp_apply, _root_.sum_apply, map_sum]
  refine Submodule.sum_mem _ fun Φ hΦ => ?_
  have h := (hD.slice κ).decI_mem_runSpanF (hW κ Φ h₀)
  rw [(mem_filter.mp hΦ).2] at h
  exact h

/-- **The operators with feed-forward of the decoded family** are the decoded operators with
feed-forward, for every causal controller. -/
theorem ffFam_fam (hD : IsFFDecoder lv' lv inF inE bad dr J Dec) (hg' : IGood A lv')
    (hg : IGood A lv) {g : (A.C.L → Bool) → A.C.L → Bool} (hc : IsCausalMap A g)
    (W : (A.C.L → Bool) → Finset lv'.B.L → H₀ →L[ℂ] StateSp (Cfg lv'.B.L lv'.B.Q) H)
    (Ω : Finset lv.B.L) :
    ffFam lv g (hD.fam W) Ω =
      (decI (ctrlD lv Dec g) (hD.isRecDecoder_ctrl hg' hg hc).1).toContinuousLinearMap ∘L
        ∑ Φ with bad Φ = Ω, ffFam lv' g W Φ := by
  ext h₀ y j
  rw [ffFam_apply, fam, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  refine (liftH_glueD (D := Dec) (g := g)
    (f' := fun p => (lv'.withCtrl g).dec (regRec lv'.B.prog p.1))
    (f := fun y => (lv.withCtrl g).dec (regRec lv.B.prog y.1))
    (hD.dec_iff hg' hg hc) _ (y, j) fun p hp => ?_).symm
  rw [sum_ffFam_apply, hp]

/-- **The total operator of the decoded family** is the decoded total operator (Lemma 15.7,
eq. (15.62)), for every causal controller. -/
theorem sum_ffFam_fam (hD : IsFFDecoder lv' lv inF inE bad dr J Dec) (hg' : IGood A lv')
    (hg : IGood A lv) {g : (A.C.L → Bool) → A.C.L → Bool} (hc : IsCausalMap A g)
    (W : (A.C.L → Bool) → Finset lv'.B.L → H₀ →L[ℂ] StateSp (Cfg lv'.B.L lv'.B.Q) H) (h₀ : H₀) :
    (∑ Ω, ffFam lv g (hD.fam W) Ω) h₀ =
      decI (ctrlD lv Dec g) (hD.isRecDecoder_ctrl hg' hg hc).1 ((∑ Φ, ffFam lv' g W Φ) h₀) := by
  rw [_root_.sum_apply, _root_.sum_apply, ← sum_fiberwise univ bad, map_sum]
  refine sum_congr rfl fun Ω _ => ?_
  rw [hD.ffFam_fam hg' hg hc, ContinuousLinearMap.comp_apply, _root_.sum_apply]
  rfl

/-- The decoded state has the norm of the state of the simulation. -/
theorem norm_sum_ffFam_fam (hD : IsFFDecoder lv' lv inF inE bad dr J Dec) (hg' : IGood A lv')
    (hg : IGood A lv) {g : (A.C.L → Bool) → A.C.L → Bool} (hc : IsCausalMap A g)
    (W : (A.C.L → Bool) → Finset lv'.B.L → H₀ →L[ℂ] StateSp (Cfg lv'.B.L lv'.B.Q) H) (h₀ : H₀) :
    ‖(∑ Ω, ffFam lv g (hD.fam W) Ω) h₀‖ = ‖(∑ Φ, ffFam lv' g W Φ) h₀‖ := by
  rw [hD.sum_ffFam_fam hg' hg hc, LinearIsometry.norm_map]

/-- **The decoder keeps the distribution of the logical record** (Lemma 15.7, eq. (15.62)), for
every causal controller. -/
theorem outDistQ_sum_ffFam_fam (hD : IsFFDecoder lv' lv inF inE bad dr J Dec) (hg' : IGood A lv')
    (hg : IGood A lv) {g : (A.C.L → Bool) → A.C.L → Bool} (hc : IsCausalMap A g)
    (W : (A.C.L → Bool) → Finset lv'.B.L → H₀ →L[ℂ] StateSp (Cfg lv'.B.L lv'.B.Q) H) (h₀ : H₀)
    (κ : A.C.L → Bool) :
    outDistQ (fun y => (lv.withCtrl g).dec (regRec lv.B.prog y.1))
        ((∑ Ω, ffFam lv g (hD.fam W) Ω) h₀) κ =
      outDistQ (fun p => (lv'.withCtrl g).dec (regRec lv'.B.prog p.1))
        ((∑ Φ, ffFam lv' g W Φ) h₀) κ := by
  rw [hD.sum_ffFam_fam hg' hg hc]
  exact (outDistQ_decH _ _ _ κ).trans (outDistQ_liftH (hD.isRecDecoder_ctrl hg' hg hc) _ κ)

/-- The decoder does not change the norms of the sums of the operators with feed-forward. -/
theorem isLocallyBounded_fam (hD : IsFFDecoder lv' lv inF inE bad dr J Dec) (hg' : IGood A lv')
    (hg : IGood A lv) {g : (A.C.L → Bool) → A.C.L → Bool} (hc : IsCausalMap A g)
    (W : (A.C.L → Bool) → Finset lv'.B.L → H₀ →L[ℂ] StateSp (Cfg lv'.B.L lv'.B.Q) H)
    {q : lv.B.L → ℝ}
    (h : IsLocallyBounded (fun Ω => ∑ Φ with bad Φ = Ω, ffFam lv' g W Φ) q) :
    IsLocallyBounded (ffFam lv g (hD.fam W)) q := by
  intro S
  have e : ∑ Ω with S ⊆ Ω, ffFam lv g (hD.fam W) Ω =
      (decI (ctrlD lv Dec g) (hD.isRecDecoder_ctrl hg' hg hc).1).toContinuousLinearMap ∘L
        ∑ Ω with S ⊆ Ω, ∑ Φ with bad Φ = Ω, ffFam lv' g W Φ := by
    ext h₀ : 1
    rw [ContinuousLinearMap.comp_apply, _root_.sum_apply, _root_.sum_apply, map_sum]
    refine sum_congr rfl fun Ω _ => ?_
    rw [hD.ffFam_fam hg' hg hc, ContinuousLinearMap.comp_apply]
  rw [e, LinearIsometry.norm_toContinuousLinearMap_comp]
  exact h S

end IsFFDecoder

end Level

end QHam
