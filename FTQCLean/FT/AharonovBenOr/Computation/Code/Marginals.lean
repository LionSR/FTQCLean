/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.LargerSpread

/-!
# Marginals of mixed states and measured effects

Correction, gate and rectangle on mixed inputs that are specified only by their marginal outside an
exceptional set, and the comparison of effects lifted through the decoder.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

/-!
## One noisy pass on mixed inputs defined only by their complementary marginal
-/

section

variable {W : Target.SetUp Q}

namespace Definition20

variable (h : Definition20 G W S q ℓ)

theorem one_pass_state (g : W.letters)
    {ρ : Act Q (side W.arity R) (side W.arity R)}
    {σ : Act Q (side (grid W.arity S) R) (side (grid W.arity S) R)}
    (hp : ρ.PosSemidef) (hs : σ.PosSemidef)
    (hin : Deviation (blocksOf W.arity S) (fun _ => k) σ
      (withReference (KrausFamily.single (h.code.columns W.arity)) ρ)) :
    let z := h.stepRows g
    ∀ (F : Finset z.net.Live), (k + F.card) * ℓ ≤ q →
    ∀ d : z.Fault F, withReference ((compareBlocks h.code h.recovery W.arity).comp
      (z.operate (z.flags F) d)) σ = withReference (KrausFamily.single g.val.val) ρ := by
  let _ := h.universal.alphabet_size
  obtain ⟨s, hx, he⟩ := hin
  intro z F hn d
  exact (h.step_patches g (k := k) hx F hn d).recover
    ((h.range.compare_tp _).comp (z.operate_tp _ _)) (h.code.columns_gram _)
    (ClosedSubgroupTangent.conjTranspose_mul_self' g.val.property) hs hp he

theorem clean_state (g : W.letters) (hk : k ≤ q)
    {ρ : Act Q (side W.arity R) (side W.arity R)}
    {σ : Act Q (side (grid W.arity S) R) (side (grid W.arity S) R)}
    (hp : ρ.PosSemidef) (hs : σ.PosSemidef)
    (hin : Deviation (blocksOf W.arity S) (fun _ => k) σ
      (withReference (KrausFamily.single (h.code.columns W.arity)) ρ)) :
    withReference (h.step g).ideal σ =
      withReference (KrausFamily.single (h.code.columns W.arity * g.val.val)) ρ := by
  let _ := h.universal.alphabet_size
  obtain ⟨s, hx, he⟩ := hin
  have hv : (h.code.columns W.arity * g.val.val)ᴴ * (h.code.columns W.arity * g.val.val) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (h.code.columns _)ᴴ,
      h.code.columns_gram, Matrix.one_mul]
    exact ClosedSubgroupTangent.conjTranspose_mul_self' g.val.property
  exact (h.clean_patches g hx hk).recover (h.step g).ideal_tp (h.code.columns_gram _)
    hv hs hp he

end Definition20

end

/-!
## Counting fresh faults on a correlated input, with no channel description of that input
-/

section

theorem ref_congr {D K : Device Q A B} (he : D.map = K.map)
    (σ : Act Q (side A R) (side A R)) :
    withReference D σ = withReference K σ := by
  rw [withReference, withReference, ← forward_product, ← forward_product, he]

theorem ref_comp (K : Device Q B C) (D : Device Q A B)
    (σ : Act Q (side A R) (side A R)) :
    withReference (K.comp D) σ = withReference K (withReference D σ) := by
  rw [withReference, withReference, withReference,
    ← forward_product, ← forward_product, ← forward_product, ← LinearMap.comp_apply]
  apply LinearMap.congr_fun
  apply pull_ext
  intro M N
  simp only [LinearMap.comp_apply, pullPair_apply, KrausFamily.map_comp,
    KrausFamily.map_single, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

variable {u : Script G A B} {p : A → J} {a : B → O} {E : Act Q A X}

/-- The printed spread condition implies the bound for all faults together. -/
theorem StepwiseSpread.spread [Nonempty Q] (h : StepwiseSpread q ℓ p a E u) :
    Spread q ℓ p a E u := by
  obtain ⟨ht, hc⟩ := h
  refine ⟨ht, ?_⟩
  intro z R ρ hρ hρ₁ σ hσ hσ₁ base f hf F hb bounds hi e
  induction F using Finset.induction_on with
  | empty =>
    rw [ref_congr (unmarked ht e), card_empty]
    simpa only [Nat.zero_mul, Nat.add_zero] using hi
  | @insert j F hj ih =>
    rw [card_insert_of_notMem hj, ← Nat.add_assoc, Nat.add_mul, one_mul] at hb
    have hstep := hc R ρ hρ hρ₁ σ hσ hσ₁ f hf F j hj (by omega)
      (fun b => bounds b + F.card * ℓ) (ih (by omega)) e
    simpa only [card_insert_of_notMem hj, Nat.add_mul, one_mul, Nat.add_assoc] using hstep

theorem Spread.accumulate_state [Nonempty Q] (h : Spread q ℓ p a E u)
    (ht : u.Timed) {ρ : Act Q (side X R) (side X R)} {σ : Act Q (side A R) (side A R)}
    (hp : ρ.PosSemidef) (htp : ρ.trace = 1) (hs : σ.PosSemidef) (hts : σ.trace = 1)
    (hin : Deviation p (fun _ => s) σ (withReference (KrausFamily.single E) ρ))
    (hclean : withReference u.ideal σ =
      withReference u.ideal (withReference (KrausFamily.single E) ρ))
    (F : Finset (schedule u ht).net.Live) (hb : (s + F.card) * ℓ ≤ q)
    (e : (schedule u ht).Fault F) :
    let z := schedule u ht
    Deviation a (fun _ => F.card * ℓ) (withReference (z.operate (z.flags F) e) σ)
      (withReference u.ideal (withReference (KrausFamily.single E) ρ)) := by
  obtain ⟨_, hc⟩ := h
  have hstep := hc R ρ hp htp σ hs hts s hin F hb (fun _ => 0)
    (by rw [hclean]; exact .refl _ _ _) e
  simpa only [Nat.zero_add] using hstep

end

/-!
## Physical marginal for the larger-spread clause on general deviated states
-/

section

variable {W : Target.SetUp Q}

namespace Definition20

variable (h : Definition20 G W S q ℓ)

theorem larger_state (g : W.letters) (hl : 1 < ℓ)
    {ρ : Act Q (side W.arity R) (side W.arity R)}
    {σ : Act Q (side (grid W.arity S) R) (side (grid W.arity S) R)}
    (hp : ρ.PosSemidef) (hs : σ.PosSemidef)
    (hin : Deviation (blocksOf W.arity S) (fun _ => k) σ
      (withReference (KrausFamily.single (h.code.columns W.arity)) ρ))
    (htp : ρ.trace = 1) (hts : σ.trace = 1) :
    let z := h.stepRows g
    ∀ (F : Finset z.net.Live), (k + F.card) * ℓ ≤ q →
    ∀ d : z.Fault F, Deviation (blocksOf W.arity S) (fun _ => F.card * ℓ)
      (withReference (z.operate (z.flags F) d) σ)
      (withReference (KrausFamily.single (h.code.columns W.arity * g.val.val)) ρ) := by
  let _ := h.universal.alphabet_size
  intro z F hn d
  have hk : k ≤ q := le_trans (Nat.le_add_right k F.card)
    ((Nat.le_mul_of_pos_right _ h.positive).trans hn)
  have he := ref_congr (h.step_encoded g) ρ
  rw [ref_comp] at he
  have hclean := (h.clean_state g hk hp hs hin).trans he.symm
  rw [← he]
  exact (h.rectangleSpread hl g).accumulate_state (h.step_timed g) hp htp hs hts hin
    hclean F hn d

end Definition20

namespace Definition20

variable (h : Definition20 G W S q 1)

theorem passes_cost (g : W.letters) (hr : 0 < r) :
    (h.step g).ticks < (h.guarded r g).ticks := by
  change (h.guarded 0 g).ticks < _
  rw [guarded_time, guarded_time]
  exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right (by omega)
    (Net.ticks_pos h.recovery)) _

end Definition20

end

/-!
## A single correction on a deviated state
-/

section

variable {c : Code Q S} {u : Script G S S}

theorem Corrects.marginal [Nonempty Q] (hc : Corrects c q u) (hk : k ≤ q)
    {ρ : Act Q (side one R) (side one R)} {σ : Act Q (side S R) (side S R)}
    (hp : ρ.PosSemidef) (hs : σ.PosSemidef)
    (hin : Deviation (oneBlock S) (fun _ => k) σ
      (withReference (KrausFamily.single c.embed) ρ)) :
    withReference u.ideal σ = withReference (KrausFamily.single c.embed) ρ := by
  obtain ⟨s, hx, he⟩ := hin
  have hx' : s.card ≤ q := (Limited.card (n := k) hx).trans hk
  have hc' : CorrectsOn (siteSplit Q s) c.embed c.embed u.ideal :=
    patches_of_channels fun a =>
      hc.exact s hx' (overwrite s a) (overwrite_tp s a) (overwrite_supported s a)
  exact hc'.recover u.ideal_tp c.gram c.gram hs hp he

variable {W : Target.SetUp Q}

namespace Definition20

variable (h : Definition20 G W S q 1)

theorem recovery_state {ρ : Act Q (side one R) (side one R)}
    {σ : Act Q (side S R) (side S R)}
    (hp : ρ.PosSemidef) (htp : ρ.trace = 1) (hs : σ.PosSemidef) (hts : σ.trace = 1)
    (hin : Deviation (oneBlock S) (fun _ => k) σ
      (withReference (KrausFamily.single h.code.embed) ρ)) :
    let z := schedule h.recovery h.repairTime
    ∀ (F : Finset z.net.Live), k + F.card ≤ q →
    ∀ d : z.Fault F, Deviation (oneBlock S) (fun _ => F.card)
      (withReference (z.operate (z.flags F) d) σ)
      (withReference (KrausFamily.single h.code.embed) ρ) := by
  let _ := h.universal.alphabet_size
  intro z F hn d
  have he := ref_congr h.corrects.clean ρ
  rw [ref_comp] at he
  have hclean := (h.corrects.marginal (Nat.le_of_add_right_le hn) hp hs hin).trans he.symm
  have hy := (h.repairSpread rfl).accumulate_state h.repairTime hp htp hs hts hin hclean F
    (by simpa only [mul_one] using hn) d
  dsimp only at hy
  rwa [mul_one, he] at hy

end Definition20

end

/-!
## Outcome effects on the whole correctable sector
-/

section

open SupportedChannel

variable [DecidableEq O]

theorem outcome_mul {K : Device Q S B} (ht : K.IsTP)
    (f : Wire A Q → O) (g : Wire B Q → O) (T : Act Q S A)
    (h : ∀ i x y, (K.op i * T) y x ≠ 0 → g y = f x) (z : O) :
    K.adjoint.map (test g z) * T = T * test f z := by
  have he (i : K.Index) : test g z * (K.op i * T) = K.op i * T * test f z := by
    ext y x
    rw [test, test, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hz : (K.op i * T) y x = 0
    · simp [hz]
    rw [h i x y hz, mul_comm]
  calc
    _ = K.effect * (T * test f z) := by
      change (∑ i, (K.op i)ᴴ * test g z * ((K.op i)ᴴ)ᴴ) * T = _
      rw [KrausFamily.effect, Matrix.sum_mul, Matrix.sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, Matrix.mul_assoc,
        he, Matrix.mul_assoc _ T, Matrix.mul_assoc]
    _ = _ := by rw [KrausFamily.isTP_iff_effect_eq_one.mp ht, Matrix.one_mul]

variable {c : Code Q S} {u : Script G S S}

theorem Corrects.logical_outcome [Nonempty Q] (hc : Corrects c q u) (hr : RecoveryRange c u)
    (hk : k ≤ q) {T : Act Q S one} (ht : T ∈ sector c k) (z : Q) :
    (logical c u).adjoint.map (test (oneBasis Q) z) * T = T * test (oneBasis Q) z := by
  refine outcome_mul hr.logical_tp _ _ _ ?_ z
  intro i x y h
  obtain ⟨a, ha⟩ := hc.logical_reads hk i T ht
  by_contra he
  have hne : y ≠ x := fun hy => he (congrArg _ hy)
  exact h (by rw [ha, Matrix.smul_apply, Matrix.one_apply_ne hne, smul_zero])

end

/-!
## Comparing lifted effects on a mixed state from its complementary marginal
-/

theorem on_marginal {s : Finset A} {E : Act Q A X} {M N : Act Q A A}
    (h : ∀ d b, M * patch (siteSplit Q s) d b E = N * patch (siteSplit Q s) d b E)
    {σ : Act Q (side A R) (side A R)} {ρ : Act Q (side X R) (side X R)}
    (hs : σ.PosSemidef) (hp : ρ.PosSemidef)
    (he : outside s σ = outside s (withReference (KrausFamily.single E) ρ)) :
    extend R M * σ = extend R N * σ := by
  obtain ⟨P, hP⟩ := state_channel hs
  obtain ⟨D, hD⟩ := state_channel hp
  rw [outside_eq, outside_eq, extend_single] at he
  let e := isolate Q R s
  have hx : SameOutside e P ((KrausFamily.single (extend R E)).comp D) := by
    rintro ⟨⟩ ⟨⟩ x y
    simp only [marginal, hP, KrausFamily.map_comp, hD, KrausFamily.map_single]
    exact congrFun (congrFun he x) y
  rw [← hP, map_on_columns, Matrix.mul_sum, Matrix.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hy : P.op i ∈ errorsAt e (extend R E) Unit := by
    refine marginal_support e hx ?_ i
    intro d b j
    change patch e d b (extend R E * D.op j.2) ∈ _
    rw [patch_mul]
    exact Submodule.subset_span ⟨d, b, D.op j.2, rfl⟩
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
  unfold errorsAt at hy
  apply congrArg (fun X : Matrix (Wire (side A R) Q) Unit ℂ => X * (P.op i)ᴴ)
  refine Submodule.span_induction
    (p := fun T : Matrix (Wire (side A R) Q) Unit ℂ =>
      fun _ => extend R M * T = extend R N * T) ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨d, b, T, rfl⟩
    unfold e
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, extend_patch, extend_mul, extend_mul, h]
  · simp
  · intro x y _ _ hx hy
    rw [Matrix.mul_add, Matrix.mul_add, hx, hy]
  intro a x _ hx
  rw [Matrix.mul_smul, Matrix.mul_smul, hx]

/-!
## Reading a sector through an arbitrary physical decoding network
-/

section

variable {α : A → Bool} {β : B → Bool} {U : Space Q B A}
    {V : Space (words S Q) B A} {c : Code Q S}
    {W : Space Q (grid B S) (grid A S)}
    {P : Book G S m} {R : Reader G S m}

variable {W : B → Space Q S S}

theorem contributing_output (h : Fits (cut c k) U V)
    {x : Wire B (words S Q)} (hx : Populated (serial (bankSpan W) V) x) :
    ∃ (H : B → Mat (words S Q) (words S Q)) (R : B → Mat (words S Q) Q) (a : Wire B Q),
      (∀ i, H i ∈ W i) ∧ Allows (cut c k).write h.output R ∧ Populated U a ∧
      ∀ i, (H i * R i) (x i) (a i) ≠ 0 := by
  obtain ⟨M, N, z, hm, hn, he⟩ := contributing_pair hx
  obtain ⟨_, ⟨H, hh, rfl⟩, he'⟩ := contributing hm (entryAfter x z N) he
  obtain ⟨_, ⟨L, R, G, _, hr, hg, rfl⟩, hf⟩ :=
    contributing (h.inside hn) (entryBefore x z (bank H)) he'
  change (bank H * (bank R * G * bank L)) x z ≠ 0 at hf
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, bank_mul, Matrix.mul_apply] at hf
  obtain ⟨b, _, hb⟩ := exists_ne_zero_of_sum_ne_zero hf
  have h₁ := left_ne_zero_of_mul hb
  rw [Matrix.mul_apply] at h₁
  obtain ⟨a, _, ha⟩ := exists_ne_zero_of_sum_ne_zero h₁
  exact ⟨H, R, a, hh, hr, ⟨G, hg, b, right_ne_zero_of_mul ha⟩,
    bank_nonzero (left_ne_zero_of_mul ha)⟩

def ReadsBlock (c : Code Q S) (k : ℕ) (vote : Wire S Q → Q)
    (child : S → Bool) (W : Space Q S S) : Prop :=
  ∀ H ∈ W, ∀ R : Matrix (Wire S Q) Q ℂ, (cut c k).write R → ∀ x a, (H * R) x a ≠ 0 →
    ∀ y : Wire S Q, Off child x y → vote y = a

def Consistent (R : Reader G S m) (c : Code Q S) (k : ℕ) (radius : ℕ := k) : Prop :=
  ∀ h, tally h ≤ k → ReadsBlock c radius R.vote (h ∘ R.last) (R.body.path h)

theorem contract_output (h : Fits (cut c k) U V) {vote : Wire S Q → Q}
    {δ : grid B S → Bool} {x y : Wire (grid B S) Q}
    (hd : ∀ i, β i = false → ReadsBlock c k vote (fun j => δ (i, j)) (W i))
    (hx : Populated (serial (bankSpan W) V) (collect B S Q x)) (hy : Off δ x y) :
    ∃ a, Populated U a ∧ Off β a (voted vote y) := by
  obtain ⟨H, R, a, hh, hr, ha, hn⟩ := contributing_output h hx
  refine ⟨fun i => if h.output i then voted vote y i else a i,
    LeftClosed.populate h.after ha ?_, ?_⟩
  · intro i hi
    simp [hi]
  intro i hi
  change (if h.output i then voted vote y i else a i) = voted vote y i
  split
  · rfl
  rename_i he
  have he' : h.output i = false := Bool.eq_false_iff.mpr he
  exact (hd i hi _ (hh i) _ (hr i he') _ _ (hn i) (collect B S Q y i)
      (fun j hj => hy (i, j) hj)).symm

end

end

/-!
## Peeling the decoder layer while retaining all old fault marks
-/

section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q ρ : ℕ}

open scoped ComplexOrder

variable {α : A → Bool} {β : B → Bool} {U : Space Q B A}
    {V : Space (words S Q) B A} {c : Code Q S}
    {W : Space Q (grid B S) (grid A S)}
    {P : Book G S m} {R : Reader G S m}

variable [Nonempty B] {e : B ↪ J}

theorem last_panel {W : Space Q (grid B S) (grid A S)}
    (hw : Fits (cut c ρ) U (grouping W)) (hr : Consistent R c k ρ)
    {h : J × Fin m → Bool} {x y : Wire (grid B S) Q}
    (hx : Populated (serial ((R.panel e).net.path h) W) x)
    (hy : Off (h ∘ R.below e) x y) :
    ∃ a, Populated U a ∧ Off (Book.promote k h ∘ e) a (voted R.vote y) := by
  let Z := fun i => R.body.path (h ∘ Prod.mk (e i))
  have hsub := (R.panel e).span h (R.panel_once e)
  have hs : serial (grouping ((R.panel e).net.path h)) (grouping W) ≤
      serial (bankSpan Z) (grouping W) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨M, hm, N, hn, rfl⟩
    exact serial_mem (hsub hm) hn
  refine contract_output (W := Z) hw ?_
    ((populated_group hx).mono ((grouping_serial _).trans hs)) hy
  intro i hi
  apply hr (h ∘ Prod.mk (e i))
  simpa only [Function.comp_apply, Book.promote, decide_eq_false_iff_not, not_lt] using hi

variable {v : Terminal G J B} {h : J × Fin m → Bool}

theorem read_panel [Nonempty Q] (l : P.LocalRule (cut c ρ) k) (hr : Consistent R c k ρ)
    (hw : Fits (cut c ρ) U (grouping W)) {x y : Wire (grid B S) Q}
    (hx : Populated ((v.expand P R).emerge h W) x)
    (hy : Off (h ∘ (v.expand P R).marks) x y) :
    ∃ a, Populated (v.emerge (Book.promote k h) U) a ∧
      Off (Book.promote k h ∘ v.marks) a (voted R.vote y) := by
  rcases v with ⟨_ | t, e⟩
  · exact last_panel (e := e) (h := h) hw hr hx hy
  change Populated (serial (serial ((R.panel e).net.path h) ((P.grow t).path h)) W) x at hx
  let hw' := ((l.fit (Classical.arbitrary Q) h t).compose hw).restrict (grouping_serial _)
  exact last_panel (e := e) (h := h) hw' hr (hx.mono (serial_reassociate _ _ _)) hy

end

section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

/-!
## Complementary marginals of basis inputs
-/

section

local instance noStartSites : IsEmpty start.Carrier := ⟨fun e => Empty.elim e⟩

namespace BasisCase

def state (x : Wire A Q) : Act Q (side A start) (side A start) :=
  Entrance.density ((split A start Q).symm (x, default))

theorem state_marginal (s : Finset A) (x : Wire A Q)
    (a b : GoodPart Q s) (i j : Wire start Q) :
    outside s (state x) (a, i) (b, j) =
      if a = (siteSplit Q s x).2 ∧ b = (siteSplit Q s x).2 then 1 else 0 := by
  classical
  rw [state, Entrance.density_formula]
  simp only [outside, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_unique,
    loadWord, Matrix.of_apply, Equiv.symm_apply_eq, Equiv.apply_symm_apply,
    Prod.ext_iff, Subsingleton.elim i default, Subsingleton.elim j default, and_true]
  let e := siteSplit Q s
  change (∑ d, (@ite ℂ (e.symm (d, a) = x) (Classical.propDecidable _) 1 0) *
    star (@ite ℂ (e.symm (d, b) = x) (Classical.propDecidable _) 1 0)) =
    if a = (e x).2 ∧ b = (e x).2 then 1 else 0
  rw [Finset.sum_eq_single_of_mem (e x).1 (mem_univ _)]
  · simp only [Equiv.symm_apply_eq, Prod.ext_iff, true_and]
    by_cases ha : a = (e x).2 <;> by_cases hb : b = (e x).2 <;> simp [ha, hb]
  intro d _ hd
  simp [Equiv.symm_apply_eq, Prod.ext_iff, hd]

theorem outside_iff (s : Finset A) (x y : Wire A Q) :
    outside s (state x) = outside s (state y) ↔ ∀ i ∉ s, x i = y i := by
  classical
  constructor
  · intro h i hi
    let u : GoodPart Q s × Wire start Q := ((siteSplit Q s x).2, default)
    have h' := congrFun (congrFun h u) u
    simp only [u, state_marginal, and_self, ite_true] at h'
    have e : (siteSplit Q s x).2 = (siteSplit Q s y).2 := by
      split at h'
      · assumption
      exact False.elim (one_ne_zero h')
    exact congrFun e ⟨i, hi⟩
  intro h
  have e : (siteSplit Q s x).2 = (siteSplit Q s y).2 :=
    funext fun i => h i.val i.property
  funext ⟨a, i⟩ ⟨b, j⟩
  rw [state_marginal, state_marginal, e]

theorem deviates_iff (x y : Wire A Q) (n : Unit → ℕ) :
    Deviation (oneBlock A) n (state x) (state y) ↔
      ∃ s : Finset A, s.card ≤ n () ∧ ∀ i ∉ s, x i = y i := by
  classical
  simp [Deviation, oneBlock, outside_iff, Unique.forall_iff]

end BasisCase

end

/-!
## Full erasure in the absence of a reference
-/

section

local instance emptyReference : IsEmpty start.Carrier := ⟨fun e => Empty.elim e⟩

namespace BasisCase

theorem outside_univ (ρ : Act Q (side A start) (side A start))
    (a b : GoodPart Q (univ : Finset A) × Wire start Q) :
    outside univ ρ a b = ρ.trace := by
  classical
  have : IsEmpty {j : A // j ∉ (univ : Finset A)} :=
    ⟨fun i => (i.property (mem_univ _)).elim⟩
  let f : BadPart Q (univ : Finset A) ≃ Wire (side A start) Q :=
    { toFun d := (isolate Q start univ).symm (d, a)
      invFun x := (isolate Q start univ x).1
      left_inv d := by simp
      right_inv x := by
        change (isolate Q start univ).symm ((isolate Q start univ x).1, a) = x
        exact (Equiv.symm_apply_eq _).mpr (Prod.ext rfl (Subsingleton.elim _ _)) }
  rw [Subsingleton.elim b a]
  exact Equiv.sum_comp f (fun i => ρ i i)

theorem full_damage (ρ σ : Act Q (side A start) (side A start))
    (h : ρ.trace = σ.trace) (n : Unit → ℕ) (hn : Fintype.card A ≤ n ()) :
    Deviation (oneBlock A) n ρ σ := by
  classical
  refine ⟨univ, ?_, ?_⟩
  · rintro ⟨⟩
    simpa [oneBlock] using hn
  funext x y
  rw [outside_univ, outside_univ, h]

end BasisCase

end

/-!
## Two output sites separate path bounds from arbitrary pairs of branches
-/

namespace BasisCase

/-- If the first marked site can be reset, a uniform old bound costs at
least one. An arbitrary joint output of trace one is then admissible. -/
theorem joint_growth {I L : Type*} {a b : Q} (hab : a ≠ b)
    {before : I → Act Q (side two start) (side two start)}
    (h : ∃ i, before i = state (doublet b a))
    (after : L → Act Q (side two start) (side two start))
    (ht : ∀ l, (after l).trace = 1) :
    Grows (oneBlock two) 1 (state (doublet a a)) before after := by
  intro n hn l
  obtain ⟨i, hi⟩ := h
  have hb := hn i
  rw [hi, deviates_iff] at hb
  obtain ⟨s, hs, he⟩ := hb
  have h0 : 0 < s.card := card_pos.mpr
    ⟨none, by by_contra hu; exact hab (he none hu).symm⟩
  apply full_damage _ _ ((ht l).trans (Entrance.density_trace _).symm)
  have h2 : Fintype.card two = 2 := by decide
  rw [h2]
  omega

/-- Quantifying the old bound for one arbitrary old channel at a time
would already fail for two independent final resets on basis states. -/
theorem pairwise_false {a b : Q} (hab : a ≠ b) :
    ¬∀ (d : Q) (e : Q × Q) (n : Unit → ℕ),
      Deviation (oneBlock two) n (state (doublet d a)) (state (doublet a a)) →
      Deviation (oneBlock two) (fun i => n i + 1) (state (doublet e.1 e.2))
        (state (doublet a a)) := by
  intro h
  have h' := h a (b, b) (fun _ => 0) (Deviation.refl _ _ _)
  obtain ⟨s, hs, he⟩ := (deviates_iff _ _ _).mp h'
  have h₀ : (none : two) ∈ s := by by_contra hu; exact hab (he none hu).symm
  have h₁ : (some () : two) ∈ s := by by_contra hu; exact hab (he (some ()) hu).symm
  have ht := Finset.card_le_card (show ({none, some ()} : Finset two) ⊆ s from
    insert_subset h₀ (singleton_subset_iff.mpr h₁))
  have h2 : ({none, some ()} : Finset two).card = 2 := by decide
  omega

end BasisCase

end

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
