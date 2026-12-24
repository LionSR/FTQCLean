/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.ResourceBoundary
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.BranchSupport
import FTQCLean.FT.AharonovBenOr.Gadget.Native.MeasuredSequence

/-!
# Recovery with supplied targets

One separately prepared target for each repetition, the complete recovery channel with its reserve,
and the charge for a disturbed target.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.RecoveryFaultSets

/-!
## Charging disturbances of supplied targets to the extraction itself

An arbitrary one-wire matrix can be absorbed at the first touching
location. Earlier gates commute even when replaced. No resampling or
factorization of the replacement distribution occurs. We then extend
the construction by linearity to coherent errors with different
supports, and iterate it for multiple damaged target digits.
-/

section

open AddressedFaultSupport ManyBody FeedbackGate RepeatedExtraction RecoveryFaultLocations

noncomputable section

section FirstTouch

variable {S : Type} [Fintype S] [DecidableEq S] {X : S → Type}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

private theorem original_ports (a : Step X) :
    a.op ∈ ManyBody.supportedOperators X a.gate.ports := by
  cases a with
  | ideal g => exact g.supported
  | replaced _ _ h => exact h

private theorem ports_tail (a : Step X) (l : List (Step X)) :
    faultPorts l ⊆ faultPorts (a :: l) := by
  cases a
  · exact Subset.rfl
  · exact subset_union_right

private theorem precompose (l : List (Step X)) (i : S) (D : Finset S)
    (ht : ∃ g ∈ l.map Step.gate, i ∈ g.ports)
    (hc : ∀ g ∈ l.map Step.gate, i ∈ g.ports → g.ports ⊆ D)
    {E : Matrix (Config X) (Config X) ℂ} (hE : E ∈ ManyBody.supportedOperators X {i}) :
    ∃ l' : List (Step X), l'.map Step.gate = l.map Step.gate ∧
      faultPorts l' ⊆ faultPorts l ∪ D ∧ evalHistory l' = evalHistory l * E := by
  induction l with
  | nil => simp at ht
  | cons a l ih =>
    by_cases h : i ∈ a.gate.ports
    · have h' := ManyBody.supportedOperators_mono (singleton_subset_iff.mpr h) hE
      let b := Step.replaced a.gate (a.op * E) (mul_mem (original_ports a) h')
      refine ⟨b :: l, rfl, union_subset ((hc _ List.mem_cons_self h).trans subset_union_right)
        ((ports_tail a l).trans subset_union_left), ?_⟩
      exact (Matrix.mul_assoc _ _ _).symm
    · have ht' : ∃ g ∈ l.map Step.gate, i ∈ g.ports := by
        obtain ⟨g, hg, hi⟩ := ht
        rcases List.mem_cons.mp hg with rfl | hm
        · contradiction
        · exact ⟨g, hm, hi⟩
      obtain ⟨l', he, hf, ho⟩ := ih ht' (fun g hg => hc g (List.mem_cons_of_mem _ hg))
      refine ⟨a :: l', by simp only [List.map_cons, he], ?_, ?_⟩
      · cases a with
        | ideal => exact hf
        | replaced =>
          exact union_subset (subset_union_left.trans subset_union_left)
            (hf.trans (union_subset_union subset_union_right Subset.rfl))
      · have hd : Disjoint {i} a.gate.ports := disjoint_singleton_left.mpr h
        have hcom := ManyBody.commute_of_mem_supportedOperators_of_disjoint hE (original_ports a) hd
        rw [evalHistory, evalHistory, ho, Matrix.mul_assoc, hcom.eq, Matrix.mul_assoc]

end FirstTouch

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] {s : Schedule I}

local notation "Wire" => RepeatedExtraction.Site I I
local notation "Reg" => (fun _ : Wire => ZMod p)
local notation "In" => RepeatedExtraction.Basis I I p
local notation "Op" => Matrix In In ℂ

theorem ExtractionHistory.absorb (H : ExtractionHistory s p) (u : Wire)
    {E : Op} (hE : E ∈ ManyBody.supportedOperators Reg {u}) :
    ∃ K : ExtractionHistory s p, K.coordinates ⊆ H.coordinates ∪ {u.2} ∧
      evalHistory K.steps = evalHistory H.steps * E := by
  have ht : ∃ g ∈ H.steps.map Step.gate, u ∈ g.ports := by
    rw [H.schedule_eq, addressedExtraction, extractionSchedule, List.map_map]
    let v := (u.1.getD u.2, u.2)
    refine ⟨_, List.mem_map.mpr ⟨v, s.all_visits v, rfl⟩, ?_⟩
    change u ∈ {(none, v.2), (some v.1, v.2)}
    rcases u with ⟨_ | j, i⟩ <;> simp [v]
  have hc : ∀ g ∈ H.steps.map Step.gate, u ∈ g.ports → g.ports ⊆ columns {u.2} := by
    rw [H.schedule_eq]
    intro g hg hu
    rcases extraction_columns_closed {u.2} s.visits g hg with hd | hs
    · exact False.elim (disjoint_left.mp hd (by simp) hu)
    · exact hs
  obtain ⟨l, hl, hf, ho⟩ := precompose _ u _ ht hc hE
  refine ⟨⟨l, hl.trans H.schedule_eq⟩, ?_, ho⟩
  intro i hi
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
  rcases mem_union.mp (hf hj) with h | h
  · exact mem_union_left _ (mem_image_of_mem _ h)
  · exact mem_union_right _ ((mem_columns _ _).mp h)

/-- Coordinate budget in a linear space of *actual* histories. Distinct
summands can have distinct touched sites. -/
def extractionSpace (s : Schedule I) (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Submodule ℂ (Matrix (RepeatedExtraction.Basis I I p) (RepeatedExtraction.Basis I I p) ℂ) :=
  Submodule.span ℂ {M | ∃ H : ExtractionHistory s p,
    H.coordinates.card ≤ n ∧ M = evalHistory H.steps}

theorem ExtractionHistory.mem {n : ℕ} (H : ExtractionHistory s p) (h : H.coordinates.card ≤ n) :
    evalHistory H.steps ∈ extractionSpace s p n :=
  Submodule.subset_span ⟨H, h, rfl⟩

theorem extractionSpace_mono {n m : ℕ} (h : n ≤ m) :
    extractionSpace s p n ≤ extractionSpace s p m := by
  apply Submodule.span_le.mpr
  rintro _ ⟨H, hH, rfl⟩
  exact H.mem (hH.trans h)

theorem extractionSpace_one {n : ℕ} {A E : Op}
    (hA : A ∈ extractionSpace s p n) (hE : E ∈ siteErrors Reg 1) :
    A * E ∈ extractionSpace s p (n + 1) := by
  change A ∈ (extractionSpace s p (n + 1)).comap (LinearMap.mulRight ℂ E)
  refine (Submodule.span_le.mpr ?_) hA
  rintro _ ⟨H, hH, rfl⟩
  change E ∈ (extractionSpace s p (n + 1)).comap (LinearMap.mulLeft ℂ (evalHistory H.steps))
  rw [siteErrors_eq_span] at hE
  refine (Submodule.span_le.mpr ?_) hE
  intro B hB
  change B.opSupport.card ≤ 1 at hB
  change evalHistory H.steps * B ∈ extractionSpace s p (n + 1)
  rcases Nat.eq_zero_or_pos B.opSupport.card with hz | hp
  · obtain ⟨c, rfl⟩ := opSupport_eq_empty_iff.mp (card_eq_zero.mp hz)
    rw [Matrix.mul_smul, Matrix.mul_one]
    exact Submodule.smul_mem _ _ (H.mem (hH.trans (Nat.le_succ _)))
  · obtain ⟨i, hi⟩ := card_eq_one.mp (show B.opSupport.card = 1 by omega)
    have h := isSupportedOn_opSupport B
    rw [hi] at h
    obtain ⟨K, hK, he⟩ := H.absorb i (ManyBody.mem_supportedOperators_iff.mpr h)
    rw [← he]
    apply K.mem
    exact (card_le_card hK).trans ((card_union_le _ _).trans
      (Nat.add_le_add hH (by simp)))

/-- Paying an arbitrary coherent target or input error by its weight.
The original history need not be clean. -/
theorem extractionSpace_mul {n m : ℕ} {A E : Op}
    (hA : A ∈ extractionSpace s p n) (hE : E ∈ siteErrors Reg m) :
    A * E ∈ extractionSpace s p (n + m) := by
  induction m generalizing E with
  | zero =>
    rw [siteErrors_eq_span] at hE
    change E ∈ (extractionSpace s p n).comap (LinearMap.mulLeft ℂ A)
    refine (Submodule.span_le.mpr ?_) hE
    intro B hB
    change B.opSupport.card ≤ 0 at hB
    obtain ⟨c, rfl⟩ := opSupport_eq_empty_iff.mp (card_eq_zero.mp (Nat.eq_zero_of_le_zero hB))
    change A * (c • 1) ∈ extractionSpace s p n
    rw [Matrix.mul_smul, Matrix.mul_one]
    exact Submodule.smul_mem _ _ hA
  | succ m ih =>
    change E ∈ (extractionSpace s p (n + (m + 1))).comap (LinearMap.mulLeft ℂ A)
    refine (Submodule.span_le.mpr ?_) (siteErrors_add_le_span_mul m 1 hE)
    rintro _ ⟨B, hB, C, hC, rfl⟩
    change A * (Bᴴ * C) ∈ extractionSpace s p (n + (m + 1))
    rw [← Matrix.mul_assoc, ← Nat.add_assoc]
    exact extractionSpace_one (ih (conjTranspose_mem_siteErrors hB)) hC

end

end

/-!
## Wiring one independently prepared target to each physical report

The tensors below describe distinct quantum registers within a fixed
draw. No factorization of the physical fault law is used. Even the
nonzero scalar of each clean preparation record is kept. Each affected
copy can contain a coherent sum of errors on different digits.
-/

section

open AddressedFaultSupport RecoveryResourceBoundary RecoveryFaultLocations
open JointExtractionFault PreparedFactory
open RepeatedExtraction (wordBasis)

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] {s : Schedule I}

local notation "W" => JointExtractionFault.Word I p
local notation "In" => JointExtractionFault.Input I p
local notation "Op" => Matrix In In ℂ
local notation "Row" => Matrix In W ℂ

/-- Raw amplitude preparation on the named sites of the extraction. -/
def install (τ : I → W → ℂ) : Row := Matrix.of fun y x =>
  (1 : Matrix W W ℂ) (wordBasis y).1 x * ∏ j, τ j ((wordBasis y).2 j)

def stock (C : LinearCode (ZMod p) I) : I → W → ℂ :=
  fun _ => syndromeTarget C.toAddSubgroup

omit [DecidableEq I] in
theorem install_ideal (C : LinearCode (ZMod p) I) (x : W) (u : In) :
    install (stock C) u x = (1 : Matrix W W ℂ) (wordBasis u).1 x *
      uniformBank C (wordBasis u).2 := rfl

omit [Fact p.Prime] in
theorem install_apply (τ : I → W → ℂ) (x : W) (y : In) (j : I) (v : W → ℂ) :
    install (Function.update τ j v) y x =
      (1 : Matrix W W ℂ) (wordBasis y).1 x *
        (v ((wordBasis y).2 j) * ∏ k ∈ univ.erase j, τ k ((wordBasis y).2 k)) := by
  rw [install, Matrix.of_apply, ← mul_prod_erase _ _ (mem_univ j), Function.update_self]
  congr 2
  exact prod_congr rfl fun k hk => by rw [Function.update_of_ne (mem_erase.mp hk).1]

def vary (τ : I → W → ℂ) (j : I) : Matrix W W ℂ →ₗ[ℂ] Row where
  toFun E := install (Function.update τ j (E *ᵥ τ j))
  map_add' E F := by
    ext y x
    simp only [install_apply, Matrix.add_mulVec, Pi.add_apply, add_mul, mul_add, Matrix.add_apply]
  map_smul' c E := by
    ext y x
    simp only [install_apply, Matrix.smul_mulVec, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    ring

theorem vary_site (τ : I → W → ℂ) (j i : I) (K : Matrix (ZMod p) (ZMod p) ℂ) :
    vary τ j (ManyBody.placeAt i K) =
      (LoadFault.target j i K).inputOp * install τ := by
  ext y u
  obtain ⟨⟨x, t⟩, rfl⟩ := (wordBasis (I := I) (J := I) (p := p)).symm.surjective y
  let ψ : Unit × W → ℂ := fun a => (1 : Matrix W W ℂ) a.2 u
  let bank := fun t : Raw I p => ∏ k, τ k (t k)
  change install (Function.update τ j (ManyBody.placeAt i K *ᵥ τ j)) _ u =
    ((LoadFault.target j i K).inputOp *ᵥ
      (fun z => loadTargets ψ bank ((), z))) (wordBasis.symm (x, t))
  rw [targetLoad_apply, install_apply, Equiv.apply_symm_apply, ManyBody.placeAt_mulVec_apply,
    sum_mul]
  apply congrArg ((1 : Matrix W W ℂ) x u * ·)
  apply sum_congr rfl
  intro a _
  rw [mul_assoc]
  apply congrArg (K (t j i) a * ·)
  unfold bank
  rw [← mul_prod_erase (univ : Finset I) (fun k =>
    τ k (Function.update t j (Function.update (t j) i a) k)) (mem_univ j), Function.update_self]
  congr 1
  exact prod_congr rfl fun k hk => by rw [Function.update_of_ne (mem_erase.mp hk).1]

section Product

variable {X Y Z : Type} [Fintype X] [Fintype Y]

def post (M : Matrix Z Y ℂ) : Matrix Y X ℂ →ₗ[ℂ] Matrix Z X ℂ where
  toFun A := M * A
  map_add' _ _ := Matrix.mul_add _ _ _
  map_smul' _ _ := Matrix.mul_smul _ _ _

def pre (M : Matrix Y X ℂ) : Matrix Z Y ℂ →ₗ[ℂ] Matrix Z X ℂ where
  toFun A := A * M
  map_add' _ _ := Matrix.add_mul _ _ _
  map_smul' _ _ := Matrix.smul_mul _ _ _

end Product

/-- The subspace of physical operators after actual target preparation
and extraction, before appending the reserve and private work wires. -/
def deliverySpace (s : Schedule I) (C : LinearCode (ZMod p) I) (n : ℕ) :
    Submodule ℂ Row :=
  (extractionSpace s p n).map (pre (install (stock C)))

private theorem digit {i : I} {E : Matrix W W ℂ} (hE : E.IsSupportedOn {i}) :
    ∃ B : Matrix (ZMod p) (ZMod p) ℂ, E = ManyBody.placeAt i B := by
  obtain ⟨B, hB⟩ := ManyBody.exists_eq_place_of_mem_supportedOperators
    (X := fun _ : I => ZMod p) hE
  let e := ManyBody.siteEquiv (fun _ : I => ZMod p) i
  refine ⟨B.submatrix e.symm e.symm, hB.trans ?_⟩
  rw [← ManyBody.place_siteEquiv_eq_placeAt]
  congr 1
  ext x y
  simp [Matrix.submatrix_apply, e]

/-- The budget counts damaged copies. Their error positions can vary
between coherent terms. The original noisy extraction is retained. -/
theorem deliver (C : LinearCode (ZMod p) I) (D : Finset I) (τ : I → W → ℂ)
    (clean : ∀ j ∉ D, ∃ a : ℂ, τ j = a • stock C j)
    (fault : ∀ j ∈ D, SelectedSupport p (stock C j) (τ j))
    {n : ℕ} {A : Op} (hA : A ∈ extractionSpace s p n) :
    A * install τ ∈ deliverySpace s C (n + D.card) := by
  induction D using Finset.induction_on generalizing τ A n with
  | empty =>
    choose a ha using fun i => clean i (notMem_empty i)
    have he : install τ = (∏ i, a i) • install (stock C) := by
      ext y x
      simp only [install, Matrix.of_apply, ha, Pi.smul_apply, smul_eq_mul, prod_mul_distrib,
        Matrix.smul_apply]
      ring
    rw [he, Matrix.mul_smul]
    exact Submodule.smul_mem _ _ ⟨A, hA, rfl⟩
  | @insert j D hj ih =>
    let σ := Function.update τ j (stock C j)
    have hs : ∀ i ∉ D, ∃ a : ℂ, σ i = a • stock C i := by
      intro i hi
      by_cases h : i = j
      · subst i
        exact ⟨1, by simp [σ]⟩
      · rw [show σ i = τ i from Function.update_of_ne h _ _]
        exact clean i (by simp [h, hi])
    have hf : ∀ i ∈ D, SelectedSupport p (stock C i) (σ i) := by
      intro i hi
      rw [show σ i = τ i from Function.update_of_ne (ne_of_mem_of_not_mem hi hj) _ _]
      exact fault i (mem_insert_of_mem hi)
    obtain ⟨E, hE, hτ⟩ := fault j (mem_insert_self _ _)
    have ht : vary σ j E = install τ := by
      change install (Function.update σ j (E *ᵥ σ j)) = _
      rw [show σ j = stock C j from Function.update_self .., ← hτ]
      simp [σ]
    rw [← ht, card_insert_of_notMem hj, show n + (D.card + 1) = n + 1 + D.card by omega]
    change E ∈ (deliverySpace s C (n + 1 + D.card)).comap ((post A).comp (vary σ j))
    rw [siteErrors_eq_span] at hE
    refine (Submodule.span_le.mpr ?_) hE
    intro B hB
    have : Nonempty I := ⟨j⟩
    obtain ⟨i, hi⟩ := card_le_one_iff_subset_singleton.mp (show B.opSupport.card ≤ 1 from hB)
    obtain ⟨K, rfl⟩ := digit ((isSupportedOn_opSupport B).mono hi)
    change A * vary σ j (ManyBody.placeAt i K) ∈ deliverySpace s C (n + 1 + D.card)
    rw [vary_site, ← Matrix.mul_assoc]
    apply ih σ hs hf
    apply extractionSpace_one hA
    have hl : (LoadFault.target j i K).inputOp.IsSupportedOn {(some j, i)} :=
      ManyBody.placeAt_mem_supportedOperators (X := fun _ : RepeatedExtraction.Site I I =>
        ZMod p) (some j, i) K
    exact hl.mem_siteErrors (by simp)

end

end

section

open AddressedFaultSupport RecoveryFaultLocations JointExtractionFault JointPhaseExtractionFault

/-!
## Complete preparation, extraction and private recovery channels

Fresh sources are normalized across the joint factory records, including
rejection. The physical output is a matrix on the data for every
configuration of the remaining wires. This retains both raw reports and
all other recovery work as part of the Kraus label.
-/

section

open RepeatedExtraction (wordBasis)
open PreparedFactory

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => JointExtractionFault.Word I p
local notation "In" => JointExtractionFault.Input I p
local notation "Out" => JointExtractionFault.Output I p
local notation "Env" => OtherPorts I p
local notation "Op" => Matrix W W ℂ

attribute [-instance] CompiledRecoveryAttachment.otherPortsFintype

noncomputable local instance sourceEnv : Fintype Env := inferInstance

/-- A fresh unnormalized ket for each record, with unit total mass. -/
structure Source (I : Type) (p : ℕ) [Fintype I] [DecidableEq I] [Fact p.Prime] where
  Label : Type
  [finite : Fintype Label]
  ket : Label → (I → ZMod p) → ℂ
  gram : ∑ l, ∑ x, star (ket l x) * ket l x = 1

attribute [instance] Source.finite

def Source.pure (u : W → ℂ) (h : ∑ x, star (u x) * u x = 1) : Source I p :=
  ⟨Unit, fun _ => u, by simpa using h⟩

def Source.uniform (C : LinearCode (ZMod p) I) : Source I p :=
  .pure (syndromeTarget C.toAddSubgroup) (syndromeTarget_normalized _)

variable (d : I → Source I p)

/-- Wiring only, with the input data untouched. -/
def prepare : KrausFamily W In :=
  ⟨(∀ j, (d j).Label), fun a => install fun j => (d j).ket (a j)⟩

private theorem install_gram (τ : I → W → ℂ) (x y : W) :
    ((install τ)ᴴ * install τ) x y =
      (1 : Op) x y * ∏ j, (∑ z, star (τ j z) * τ j z) := by
  rw [Matrix.mul_apply, ← Equiv.sum_comp wordBasis.symm, Fintype.sum_prod_type,
    Fintype.prod_sum (κ := fun _ : I => W)]
  rw [sum_eq_single x]
  · by_cases h : x = y
    · subst y
      simp only [Matrix.conjTranspose_apply, install, Matrix.of_apply, Equiv.apply_symm_apply,
        Matrix.one_apply, ↓reduceIte, one_mul, star_prod, prod_mul_distrib]
    · simp [Matrix.conjTranspose_apply, install, Matrix.one_apply, h]
  · intro z _ h
    simp [Matrix.conjTranspose_apply, install, Matrix.one_apply, h]
  · simp

theorem prepare_tp : (prepare d).IsTP := by
  change ∑ a : (∀ j, (d j).Label), (install (fun j => (d j).ket (a j)))ᴴ *
    install (fun j => (d j).ket (a j)) = 1
  ext x y
  rw [Matrix.sum_apply]
  simp only [install_gram, ← mul_sum]
  have h := Fintype.prod_sum (κ := fun j => (d j).Label)
    (fun j a => ∑ z, star ((d j).ket a z) * (d j).ket a z)
  rw [← h]
  simp only [Source.gram, prod_const_one, mul_one]

def Quality (C : LinearCode (ZMod p) I) (D : Finset I) : Prop :=
  (∀ j ∉ D, ∀ a, ∃ c : ℂ, (d j).ket a = c • stock C j) ∧
  (∀ j ∈ D, ∀ a, SelectedSupport p (stock C j) ((d j).ket a))

theorem prepare_delivery {s : Schedule I} {C : LinearCode (ZMod p) I}
    {D : Finset I} (h : Quality d C D) (a : (prepare d).Index)
    (H : ExtractionHistory s p) :
    evalHistory H.steps * (prepare d).op a ∈
      deliverySpace s C (H.coordinates.card + D.card) :=
  deliver C D (fun j => (d j).ket (a j)) (fun j hj => h.1 j hj (a j))
    (fun j hj => h.2 j hj (a j)) (H.mem le_rfl)

/-- The data matrix in one configuration of all output work wires. -/
def slice (k : Env) : Matrix Out W ℂ →ₗ[ℂ] Op where
  toFun M := M.submatrix (fun y => outputSplit.symm (y, k)) id
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def splitWork (K : KrausFamily W Out) : KrausFamily W W :=
  ⟨K.Index × Env, fun a => slice a.2 (K.op a.1)⟩

theorem splitWork_tp {K : KrausFamily W Out} (h : K.IsTP) : (splitWork K).IsTP := by
  change ∑ a : K.Index × Env, (slice a.2 (K.op a.1))ᴴ * slice a.2 (K.op a.1) = 1
  rw [Fintype.sum_prod_type, ← show ∑ a, (K.op a)ᴴ * K.op a = 1 from h]
  apply sum_congr rfl
  intro a _
  ext x y
  rw [Matrix.sum_apply, Matrix.mul_apply, ← Equiv.sum_comp outputSplit.symm,
    Fintype.sum_prod_type, sum_comm]
  rfl

/-- An actual half-round. Reserve and blank work allocation are ideal
here. Every addressed gate, including each listed wait, acts in sequence. -/
def half (A : KrausFamily In In) (T : KrausFamily Out Out) : KrausFamily W W :=
  let D := A.comp (prepare d)
  splitWork ⟨D.Index × T.Index, fun a =>
    T.op a.2 * basisInjection (attachTailEmbedding 0) * D.op a.1⟩

theorem half_tp {A : KrausFamily In In} {T : KrausFamily Out Out}
    (hA : A.IsTP) (hT : T.IsTP) : (half d A T).IsTP := by
  apply splitWork_tp
  exact kraus_stitch_gram _ _ _ (basisInjection_gram _) (hA.comp (prepare_tp d)) hT

def rotated (c : I → (ZMod p)ˣ) (K : KrausFamily W W) : KrausFamily W W :=
  let U := weightedFourierCircuit p c
  ⟨K.Index, fun a => U.adjoint.op * K.op a * U.op⟩

theorem rotated_tp (c : I → (ZMod p)ˣ) {K : KrausFamily W W} (h : K.IsTP) :
    (rotated c K).IsTP := by
  let U := weightedFourierCircuit p c
  have hU : U.opᴴ * U.op = 1 := Matrix.mem_unitaryGroup_iff'.mp U.op_mem_unitaryGroup
  have hV : U.adjoint.opᴴ * U.adjoint.op = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.adjoint.op_mem_unitaryGroup
  change ∑ a, (U.adjoint.op * K.op a * U.op)ᴴ * (U.adjoint.op * K.op a * U.op) = 1
  calc
    _ = U.opᴴ * (∑ a, (K.op a)ᴴ * K.op a) * U.op := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine sum_congr rfl fun _ _ => ?_
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U.adjoint.opᴴ U.adjoint.op, hV, Matrix.one_mul]
    _ = 1 := by rw [show ∑ a, (K.op a)ᴴ * K.op a = 1 from h, Matrix.mul_one, hU]

end

end

/-!
## Exact identification of the physical matrices at fixed work records

Both raw readouts are functions of their respective final work
configurations. Slicing by work therefore implements precisely the
two original projectors, including all amplitudes that interfered
upstream of these projectors.
-/

section

open RecoveryResourceBoundary RecoveryLaneFault TwoBlockSumBoundary
open RepeatedExtraction (wordBasis)

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => JointExtractionFault.Word I p
local notation "In" => JointExtractionFault.Input I p
local notation "Out" => JointExtractionFault.Output I p
local notation "Env" => OtherPorts I p
local notation "Op" => Matrix W W ℂ

noncomputable local instance mvCode (C : LinearCode (ZMod p) I) : Fintype C := Fintype.ofFinite C

attribute [-instance] CompiledRecoveryAttachment.otherPortsFintype

noncomputable local instance mvEnv : Fintype Env := inferInstance

theorem install_mulVec (C : LinearCode (ZMod p) I) (v : W → ℂ) :
    install (stock C) *ᵥ v =
      embeddedResource (halfTargetEmbedding C) (fun _ => targetAmplitude C) v := by
  classical
  funext y
  obtain ⟨⟨x, t⟩, rfl⟩ := (wordBasis (I := I) (J := I) (p := p)).symm.surjective y
  have he : (install (stock C) *ᵥ v) (wordBasis.symm (x, t)) = uniformBank C t * v x := by
    simp [Matrix.mulVec, dotProduct, install_ideal, Matrix.one_apply, ite_mul]
  rw [he, uniformBank_apply]
  by_cases h : ∀ i, t i ∈ C
  · rw [ite_eq_left h]
    exact (embeddedResource_on (halfTargetEmbedding C) (fun _ => targetAmplitude C) v x
      (fun i => ⟨t i, h i⟩)).symm
  · rw [ite_eq_right h, zero_mul]
    symm
    apply embeddedResource_off
    rintro ⟨⟨z, a⟩, ha⟩
    have hh : (fun i => (a i).val) = t := congrArg Prod.snd (wordBasis.symm.injective ha)
    exact h (fun i => (congrFun hh i) ▸ (a i).property)

/-- The physical matrices from delivered words to data slices. -/
def cut (b : W) (T : Matrix Out Out ℂ) (k : Env) : Matrix In W ℂ →ₗ[ℂ] Op :=
  (slice k).comp (post (T * basisInjection (attachTailEmbedding b)))

theorem cut_eval {R : Type} (b : W) (C : LinearCode (ZMod p) I)
    (A : Matrix In In ℂ) (T : Matrix Out Out ℂ) (k : Env) (v : R × W → ℂ) (r : R) :
    cut b T k (A * install (stock C)) *ᵥ (fun x => v (r, x)) =
      fun x => runHalfInput C b A T v (r, outputSplit.symm (x, k)) := by
  let L := T * basisInjection (attachTailEmbedding b)
  funext x
  change ((L * (A * install (stock C))) *ᵥ (fun y => v (r, y))) (outputSplit.symm (x, k)) =
    (fun z => runHalfInput C b A T v (r, z)) (outputSplit.symm (x, k))
  rw [runHalfInput_mulVec, ← Matrix.mul_assoc, ← Matrix.mulVec_mulVec, install_mulVec]

private theorem inverse_eval {R : Type} (M : Op) (v : R × Out → ℂ) (r : R) (k : Env) :
    M *ᵥ (fun x => v (r, outputSplit.symm (x, k))) =
      fun x => onData M v (r, outputSplit.symm (x, k)) := by
  funext y
  have hd : readData (outputSplit.symm (y, k)) = y :=
    congrArg Prod.fst (outputSplit.apply_symm_apply (y, k))
  have hs (x : W) : setData (outputSplit.symm (y, k)) x = outputSplit.symm (x, k) := by
    funext ⟨i, t⟩
    by_cases h : t = .inr 0 <;> simp [setData, outputSplit, h]
  change _ = M.mulVec (fun x => v (r, setData (outputSplit.symm (y, k)) x))
    (readData (outputSplit.symm (y, k)))
  simp only [hd, hs]

variable {B C : LinearCode (ZMod p) I} {qX qZ : ℕ} {sX sZ : Schedule I}
  {waitsX waitsZ : List (PrivateReports.Site I p)}

def stitched (c : I → (ZMod p)ˣ) (K L : Op) : Op :=
  (weightedFourierCircuit p c).adjoint.op * L * (weightedFourierCircuit p c).op * K

set_option maxHeartbeats 800000 in
-- Both large rectangular matrices specialize to their original scheduled operators.
/-- Matrix equality, before taking norms or summing over any records. -/
theorem stitched_eq (HX : ExtractionHistory sX p) (TX : TailHistory B qX sX.order waitsX)
    (HZ : ExtractionHistory sZ p) (TZ : TailHistory C qZ sZ.order waitsZ)
    (c : I → (ZMod p)ˣ) (k l : Env) (bX bZ : W) :
    stitched c (cut bX (evalHistory TX.steps) k (evalHistory HX.steps * install (stock B)))
      (cut bZ (evalHistory TZ.steps) l (evalHistory HZ.steps * install (stock C))) =
      (selectedRecoveryMatrix HX TX HZ TZ c 0 0 bX bZ (earlierRaw k) (earlierRaw l)).submatrix
        (fun x => ((k, l), x)) id := by
  apply Matrix.ext_of_mulVec_single
  intro j
  let v : Unit × W → ℂ := fun y => (Pi.single j 1 : W → ℂ) y.2
  let U := weightedFourierCircuit p c
  let x := runHalfInput B bX (evalHistory HX.steps) (evalHistory TX.steps) v
  let y := wordAction U.op (keepEarlierPorts x)
  let z := runHalfInput C bZ (evalHistory HZ.steps) (evalHistory TZ.steps) y
  have hx := cut_eval bX B (evalHistory HX.steps) (evalHistory TX.steps) k v ()
  have hz := cut_eval bZ C (evalHistory HZ.steps) (evalHistory TZ.steps) l y ((), k)
  have hid : QuditPauli.toMatrix (⟨(0 : W), 0, 0⟩ : QuditPauli p I) = 1 :=
    map_one QuditPauli.toMatrix
  have hv : wordAction (1 : Op) v = v := by
    funext a
    exact congrFun (Matrix.one_mulVec _) a.2
  have hright (u : W) :
      (selectedRecoveryMatrix HX TX HZ TZ c 0 0 bX bZ (earlierRaw k) (earlierRaw l)).mulVec
          (fun x => v ((), x)) ((k, l), u) =
        onData U.adjoint.op z (((), k), outputSplit.symm (u, l)) := by
    rw [selectedRecoveryMatrix_eval _ _ _ _ _ _ _ _ _ _ _ v () u (k, l)]
    simp only [selectedRecovery, LinearMap.comp_apply, hid, hv]
    change (if earlierRaw k = earlierRaw k ∧
        PrivateReports.readRaw (outputSplit.symm (u, l)) = earlierRaw l
      then onData U.adjoint.op z (((), k), outputSplit.symm (u, l)) else 0) = _
    exact ite_eq_left ⟨rfl, rfl⟩
  let K := cut bX (evalHistory TX.steps) k (evalHistory HX.steps * install (stock B))
  let L := cut bZ (evalHistory TZ.steps) l (evalHistory HZ.steps * install (stock C))
  have hleft : stitched c K L *ᵥ (fun x => v ((), x)) =
      fun u => onData U.adjoint.op z (((), k), outputSplit.symm (u, l)) := by
    change (U.adjoint.op * L * U.op * K) *ᵥ _ = _
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [show K *ᵥ (fun x => v ((), x)) = _ from hx]
    change U.adjoint.op *ᵥ (L *ᵥ (fun a => y (((), k), a))) = _
    rw [show L *ᵥ (fun a => y (((), k), a)) = _ from hz]
    exact inverse_eval U.adjoint.op z ((), k) l
  funext u
  exact (congrFun hleft u).trans (hright u).symm

end

end

/-!
## Installing a coherent zero-state reserve in the private recovery tail

SIAM §4.11 uses one other *block* for the conditional swaps. It can
be entangled across sites. The label of a source branch is retained,
whereas its word is never measured. Orthogonality comes from the
separate physical reserve register.
-/

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => JointExtractionFault.Word I p
local notation "In" => JointExtractionFault.Input I p
local notation "Out" => JointExtractionFault.Output I p
local notation "Env" => OtherPorts I p

omit [DecidableEq I] in
theorem reserve_unique {a b : W} {v u : In}
    (h : attachTailEmbedding a v = attachTailEmbedding b u) : a = b := by
  funext i
  exact congrFun h (i, .inr 1)

theorem reserve_gram (a b : W) :
    (basisInjection (attachTailEmbedding a))ᴴ * basisInjection (attachTailEmbedding b) =
      if a = b then (1 : Matrix In In ℂ) else 0 := by
  by_cases h : a = b
  · rw [h, ite_eq_left rfl, basisInjection_gram]
  rw [ite_eq_right h]
  ext v u
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine sum_eq_zero fun x _ => ?_
  rw [Matrix.conjTranspose_apply]
  by_cases he : x = attachTailEmbedding a v
  · have hn : x ≠ attachTailEmbedding b u := fun h' => h (reserve_unique (he.symm.trans h'))
    simp [basisInjection, hn]
  · simp [basisInjection, he]

variable (s : Source I p)

def attach : KrausFamily In Out :=
  ⟨s.Label, fun j => ∑ b, s.ket j b • basisInjection (attachTailEmbedding b)⟩

theorem attach_tp : (attach s).IsTP := by
  have he (j : s.Label) : ((attach s).op j)ᴴ * (attach s).op j =
      (∑ b, star (s.ket j b) * s.ket j b) • (1 : Matrix In In ℂ) := by
    change (∑ b, s.ket j b • basisInjection (attachTailEmbedding b))ᴴ *
      (∑ b, s.ket j b • basisInjection (attachTailEmbedding b)) = _
    rw [Matrix.conjTranspose_sum, Matrix.sum_mul, sum_smul]
    refine sum_congr rfl fun b _ => ?_
    rw [Matrix.mul_sum, sum_eq_single_of_mem b (mem_univ _)]
    · rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, reserve_gram,
        ite_eq_left rfl, smul_smul]
    · intro a _ ha
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, reserve_gram,
        ite_eq_right (Ne.symm ha), smul_zero, smul_zero]
  change ∑ j : s.Label, ((attach s).op j)ᴴ * (attach s).op j = 1
  simp only [he, ← sum_smul, s.gram, one_smul]

def reserveHalf (d : I → Source I p) (A : KrausFamily In In) (T : KrausFamily Out Out) :
    KrausFamily W W :=
  let D := A.comp (prepare d)
  let N := T.comp (attach s)
  splitWork ⟨D.Index × N.Index, fun a => N.op a.2 * D.op a.1⟩

theorem reserveHalf_tp (d : I → Source I p) {A : KrausFamily In In} {T : KrausFamily Out Out}
    (hA : A.IsTP) (hT : T.IsTP) : (reserveHalf s d A T).IsTP := by
  apply splitWork_tp
  let D := A.comp (prepare d)
  let N := T.comp (attach s)
  have he : (N.comp D).IsTP := (hT.comp (attach_tp s)).comp (hA.comp (prepare_tp d))
  change (∑ j : N.Index × D.Index, (N.op j.1 * D.op j.2)ᴴ * (N.op j.1 * D.op j.2)) = 1 at he
  change (∑ j : D.Index × N.Index, (N.op j.2 * D.op j.1)ᴴ * (N.op j.2 * D.op j.1)) = 1
  rw [Fintype.sum_prod_type] at he ⊢
  exact sum_comm.trans he

theorem attached_slice (i : s.Label) (T : Matrix Out Out ℂ) (k : Env) (X : Matrix In W ℂ) :
    slice k (T * (attach s).op i * X) =
      ∑ b, s.ket i b • cut b T k X := by
  change slice k (T * (∑ b, s.ket i b • basisInjection (attachTailEmbedding b)) * X) = _
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    map_sum, map_smul]
  rfl

end

end

end FTQCLean.AharonovBenOr.RecoveryFaultSets
