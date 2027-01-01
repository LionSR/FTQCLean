/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.Program.FinalState
import FTQCLean.FT.Universal.Program.GateWord
import FTQCLean.FT.Hamiltonian.MagicTower.MagicDistill

/-!
# The program of a Clifford + `T` word under coherent faults

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026), Sections 13.4,
13.5 and 15.8.3. The program of a Clifford + `T` word with `r` rounds of distillation
(`FProg.gword`), whose register is read at the end. A fault path is good if its faults are all at
injections of raw magic states and contain no malignant set of raw states of a factory. On the good
fault paths the final states are the state of the word on the register, in a product with the other
qubits, so that every superposition of them has the outcome law of the word. The bad fault paths
have a small total amplitude: two bad inputs of a distillation are bad together, so the amplitude of
the injections is suppressed doubly exponentially in `r`.

## Main definitions

* `FProg.goodPaths`: the good fault paths.
* `FProg.wordProg`, `FProg.GQ`, `FProg.lenG`: the program of the word, its qubits and its number of
  locations.

## Main statements

* `FProg.ampLE_goodPaths`: the total amplitude of the bad fault paths.
* `FProg.sharpOn_wordProg`: the outcome law of all superpositions of good fault paths.
* `FProg.confined_wordProg`: the final states of the good fault paths.
* `FProg.sharpClose_wordProg`: both together.
-/

open Finset Matrix

namespace HilbertMB

namespace MemTower

namespace FProg

open HilbertStrip MemEC CSSTower HTower STower MTower MInj DistillTower MagicRealize CDist QHam
  AmplitudeRep

section Good

variable {O Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit O) (M : MagicIn A Rm)
  (F : Fac)

/-- A reset is a location of the program. -/
theorem resetLoc_lt_progKs (B : FCircuit O) (J : Finset B.C.Q) (x : UQ B) :
    resetLoc x < (progKs B J).length + 2 := by
  have h1 := resetLoc_lt x
  have h2 : Fintype.card (UQ B) ≤ (progKs B J).length := by
    rw [progKs, List.length_append, length_resetKs]
    exact Nat.le_add_right _ _
  omega

/-- The injections of the raw magic states of the factory of the magic qubit `i`. -/
noncomputable def leafLoc (i : Rm) :
    F.Lv ↪ Fin ((progKs (comp A M F) (leafSet A M F)).length + 2) where
  toFun x := ⟨resetLoc (Sum.inl (leafQ A M F (i, x)) : UQ (comp A M F)),
    resetLoc_lt_progKs _ _ _⟩
  inj' _ _ h := congrArg Prod.snd (leafQ_injective A M F
    (Sum.inl_injective (resetLoc_injective (Fin.mk.inj_iff.mp h))))

/-- **The good fault paths of the program of a composite with factories**: all faults are at
injections, and those of no factory contain a malignant set. -/
def goodPaths : Set (Finset (Fin ((progKs (comp A M F) (leafSet A M F)).length + 2))) :=
  {Φ | (∀ j ∈ Φ, (kindOfList (.inr none) (progKs (comp A M F) (leafSet A M F)) j).IsInj) ∧
    ∀ i, ∀ S ∈ F.mal, ¬ S.map (leafLoc A M F i) ⊆ Φ}

/-- **The total amplitude of the bad fault paths** (Gottesman, Section 13.4, for coherent faults):
with the rate `ω` at the injections and `c` at the other locations, it is at most
`(1 + c) ^ N (1 + malCost r ω) ^ K - 1`, `N` the number of locations and `K` the number of magic
qubits. -/
theorem ampLE_goodPaths (r : ℕ) {c ω : ℝ} (hc : 0 ≤ c) (hω : 0 ≤ ω) :
    AmpLE (goodPaths A M (Fac.depth r))
      (fun j => if (kindOfList (.inr none) (progKs (comp A M (Fac.depth r))
        (leafSet A M (Fac.depth r))) j).IsInj then ω else c)
      ((1 + c) ^ ((progKs (comp A M (Fac.depth r)) (leafSet A M (Fac.depth r))).length + 2) *
        (1 + malCost r ω) ^ Fintype.card Rm - 1) := by
  classical
  intro V _ _ W hW
  set F := Fac.depth r
  set N := (progKs (comp A M F) (leafSet A M F)).length + 2 with hN
  let inj : Fin N → Prop := fun j =>
    (kindOfList (.inr none) (progKs (comp A M F) (leafSet A M F)) j).IsInj
  let ρ : Fin N → ℝ := fun j => if inj j then ω else c
  have hρ0 : ∀ l, 0 ≤ ρ l := fun l => by
    simp only [ρ]
    split_ifs
    · exact hω
    · exact hc
  have hinj : ∀ i x, inj (leafLoc A M F i x) := fun i x =>
    (isInj_kindOfList_progKs_iff _ _ _).2 ⟨_, mem_image_of_mem _ (mem_univ (i, x)), rfl⟩
  let ι := {j : Fin N // ¬ inj j} ⊕ Rm
  let Cs : ι → Finset (Fin N) := Sum.elim (fun j => {j.val}) fun i => univ.map (leafLoc A M F i)
  let Gs : ι → Finset (Fin N) → ℝ :=
    Sum.elim (fun j Φ => if j.val ∈ Φ then 1 else 0)
      fun i Φ => if ∃ S ∈ F.mal, S.map (leafLoc A M F i) ⊆ Φ then 1 else 0
  let κs : ι → ℝ := Sum.elim (fun _ => c) fun _ => malCost r ω
  have hrep : ∀ i ∈ (univ : Finset ι), HasRepW ρ (Cs i) (Gs i) (κs i) := by
    rintro (j | i) -
    · have h1 := hasRepW_mem ρ j.val
      rwa [show ρ j.val = c from ite_eq_right j.property] at h1
    · exact hasRepW_mal r (leafLoc A M F i) hρ0 fun x => (ite_eq_left (hinj i x)).le
  have hdis : ((univ : Finset ι) : Set ι).PairwiseDisjoint Cs := by
    rintro (l | k) - (l' | k') - hne <;> refine disjoint_left.mpr fun a ha ha' => ?_ <;>
      simp only [Cs, Sum.elim_inl, Sum.elim_inr, mem_singleton, mem_map, mem_univ,
        true_and] at ha ha'
    · exact hne (by rw [Subtype.ext (ha.symm.trans ha')])
    · obtain ⟨x, hx⟩ := ha'
      exact l.property (ha ▸ hx ▸ hinj k' x)
    · obtain ⟨x, hx⟩ := ha
      exact l'.property (ha' ▸ hx ▸ hinj k x)
    · obtain ⟨x, rfl⟩ := ha
      obtain ⟨y, hy⟩ := ha'
      have h1 := leafQ_injective A M F
        (Sum.inl_injective (resetLoc_injective (Fin.mk.inj_iff.mp hy)))
      exact hne (by rw [(Prod.mk.inj h1).1])
  have h := hasRepW_one_sub_prod univ hrep hdis hρ0
  have hval : ∀ i Φ, Gs i Φ = 0 ∨ Gs i Φ = 1 := by
    rintro (l | k) Φ <;> simp only [Gs, Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;> simp
  have hG : ∀ Φ, (1 - ∏ i ∈ univ, (1 - Gs i Φ)) = if Φ ∉ goodPaths A M F then 1 else 0 := by
    intro Φ
    rw [one_sub_prod_one_sub_eq_ite _ fun i => hval i Φ]
    refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨l | k, hi⟩ ⟨h1, h2⟩
      · simp only [Gs, Sum.elim_inl, ite_eq_left_iff, zero_ne_one, imp_false, not_not] at hi
        exact l.property (h1 _ hi)
      · simp only [Gs, Sum.elim_inr, ite_eq_left_iff, zero_ne_one, imp_false, not_not] at hi
        obtain ⟨S, hS, hΦ⟩ := hi
        exact h2 k S hS hΦ
    · intro hΦ
      by_contra hne
      push Not at hne
      refine hΦ ⟨fun j hj => ?_, fun i S hS hS' => ?_⟩
      · by_contra hj'
        exact hne (.inl ⟨j, hj'⟩) (ite_eq_left hj)
      · exact hne (.inr i) (ite_eq_left ⟨S, hS, hS'⟩)
  have hcost : ∏ i ∈ (univ : Finset ι), (1 + κs i) - 1 ≤
      (1 + c) ^ N * (1 + malCost r ω) ^ Fintype.card Rm - 1 := by
    rw [Fintype.prod_sum_type]
    simp only [κs, Sum.elim_inl, Sum.elim_inr, prod_const, card_univ]
    have h0 := malCost_nonneg r hω
    gcongr
    · linarith
    · exact (Fintype.card_subtype_le _).trans (Fintype.card_fin N).le
  have key := norm_sum_smul_le_of_hasRepW hW ((h.congr hG).mono (subset_univ _) hcost)
  convert key using 2
  rw [sum_filter]
  refine sum_congr rfl fun Φ _ => ?_
  split_ifs <;> simp

end Good

section Word

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The qubits of the program of a Clifford + `T` word** without its final measurements, with `r`
rounds of distillation. -/
def GQ (gl : List (RGate ι)) (r : ℕ) : Type :=
  UQ (gword gl r)

noncomputable instance (gl : List (RGate ι)) (r : ℕ) : Fintype (GQ gl r) :=
  inferInstanceAs (Fintype (UQ (gword gl r)))

noncomputable instance (gl : List (RGate ι)) (r : ℕ) : DecidableEq (GQ gl r) :=
  inferInstanceAs (DecidableEq (UQ (gword gl r)))

instance (gl : List (RGate ι)) (r : ℕ) : Nonempty (GQ gl r) :=
  ⟨(Sum.inr none : UQ (gword gl r))⟩

/-- The locations of the program of a word without its final measurements. -/
noncomputable def lenG (gl : List (RGate ι)) (r : ℕ) : ℕ :=
  (progKs (gword gl r) (leafSet (gcons gl.get) (gmag gl.get) (Fac.depth r))).length

/-- **The program of a Clifford + `T` word** with `r` rounds of distillation: the program of
`gword gl r`, whose register is read at the end. -/
noncomputable def wordProg (gl : List (RGate ι)) (r : ℕ) :
    QSpec (GQ gl r) (lenG gl r) (ι → F2) :=
  QSpec.ofList (Q := UQ (gword gl r)) (.inr none)
    (progKs (gword gl r) (leafSet (gcons gl.get) (gmag gl.get) (Fac.depth r)))
    (valid_progKs _ _) fun _ x i => x (.inl (.inl (.inl i)))

/-- The program has at most `locU r k m` locations, for a word of `k` gates on `m` qubits. -/
theorem lenG_add_two_le (gl : List (RGate ι)) (r : ℕ) :
    lenG gl r + 2 ≤ locU r gl.length (Fintype.card ι) :=
  length_gword_le gl r _

/-- The program resets every qubit. -/
theorem card_GQ_le (gl : List (RGate ι)) (r : ℕ) : Fintype.card (GQ gl r) ≤ lenG gl r := by
  change Fintype.card (UQ (gword gl r)) ≤ (progKs _ _).length
  rw [progKs, List.length_append, length_resetKs]
  exact Nat.le_add_right _ _

/-- The state of the word is normalized. -/
theorem sum_norm_wordVec_sq (gl : List (RGate ι)) : ∑ x, ‖wordVec gl x‖ ^ 2 = 1 := by
  simp only [norm_wordVec_sq]
  exact (isProbDist_wordLaw gl).sum_eq_one

/-- The register qubits of the program of a word. -/
def gReg (gl : List (RGate ι)) (r : ℕ) (i : ι) : GQ gl r :=
  (.inl (.inl (.inl i)) : UQ (gword gl r))

theorem gReg_injective (gl : List (RGate ι)) (r : ℕ) : Function.Injective (gReg gl r) :=
  fun _ _ h => Sum.inl_injective (Sum.inl_injective (Sum.inl_injective h))

/-- **The final states of the good fault paths**: the state of the word on the register, in a
product with the other qubits. -/
theorem confined_wordProg (gl : List (RGate ι)) (r : ℕ) {Φ : Finset (Fin (lenG gl r + 2))}
    (hΦ : Φ ∈ goodPaths (gcons gl.get) (gmag gl.get) (Fac.depth r)) :
    (wordProg gl r).Confined Φ fun _ => prodSub (gReg gl r) (wordVec gl) := by
  classical
  let reg : ι → UQ (gword gl r) := gReg gl r
  refine confined_of_branches (gword gl r) (plain_gword gl r)
    (leafSet (gcons gl.get) (gmag gl.get) (Fac.depth r)) (fun _ x i => x (.inl (.inl (.inl i))))
    (fun j hj => (isInj_kindOfList_progKs_iff _ _ _).1 (hΦ.1 j hj)) fun ψ hz hT m c => ?_
  obtain ⟨w, hw⟩ := exists_consK_gword gl r (ψ := ψ)
    (fun i => univ.filter fun x => leafLoc (gcons gl.get) (gmag gl.get) (Fac.depth r) i x ∈ Φ)
    (fun i S hS hS' => hΦ.2 i S hS fun j hj => by
      obtain ⟨x, hx, rfl⟩ := mem_map.1 hj
      exact (mem_filter.1 (hS' hx)).2)
    (fun i x hx => hT _ (mem_image_of_mem _ (mem_univ (i, x))) fun j hj e => hx
      (mem_filter.2 ⟨mem_univ _, by rwa [show leafLoc (gcons gl.get) (gmag gl.get)
        (Fac.depth r) i x = j from Fin.ext e.symm]⟩))
    (fun q hq => hz _ fun hm => by
      obtain ⟨⟨i, y⟩, -, hy⟩ := Finset.mem_image.mp hm
      simp only [leafQ, gr] at hy
      split_ifs at hy
      exact hq i (Sum.inl_injective hy)) m
  rw [hw]
  refine Set.mem_of_eq_of_mem ?_ (mem_prodSub (reg := reg) (φ := wordVec gl)
    (w := fun τ => if τ ∘ Sum.inr = c then
      w (Sum.elim (fun i => τ (.inl (.inl (.inr i)))) fun i => τ (.inl (.inr i))) else 0)
    fun τ τ' h => ?_)
  · funext τ
    simp only [liftR]
    split_ifs
    · rfl
    · exact (mul_zero _).symm
  · have h1 : τ ∘ Sum.inr = τ' ∘ Sum.inr := funext fun q => h _ fun i => Sum.inl_ne_inr
    have h2 : (Sum.elim (fun i => τ (.inl (.inl (.inr i)))) fun i => τ (.inl (.inr i)) :
        Fin gl.length ⊕ (TIdx gl.get × (Fac.depth r).Q) → F2) =
        Sum.elim (fun i => τ' (.inl (.inl (.inr i)))) fun i => τ' (.inl (.inr i)) := by
      funext q
      rcases q with i | i
      · exact h _ fun j e => Sum.inl_ne_inr (Sum.inl_injective (Sum.inl_injective e))
      · exact h _ fun j e => Sum.inl_ne_inr (Sum.inl_injective e)
    simp only [h1, h2]

/-- **The outcome law of the superpositions of good fault paths** is that of the word. -/
theorem sharpOn_wordProg (gl : List (RGate ι)) (r : ℕ) :
    (wordProg gl r).SharpOn (goodPaths (gcons gl.get) (gmag gl.get) (Fac.depth r))
      (wordLaw gl) := by
  classical
  refine ⟨fun _ => prodSub (gReg gl r) (wordVec gl), ?_, fun Φ hΦ => confined_wordProg gl r hΦ⟩
  rw [show wordLaw gl = fun x => ‖wordVec gl x‖ ^ 2 from
    funext fun x => (norm_wordVec_sq gl x).symm]
  exact hasLaw_prodSub _ (gReg_injective gl r) (fun _ _ => rfl) (sum_norm_wordVec_sq gl)

/-- **The total amplitude of the bad fault paths of the program of a word**, with the rate `ω` at
the injections and `c` at the other locations: `(1 + c) ^ N (1 + malCost r ω) ^ k - 1`, for a word
of `k` gates and a program of `N` locations. -/
theorem ampLE_wordProg (gl : List (RGate ι)) (r : ℕ) {c ω : ℝ} (hc : 0 ≤ c) (hω : 0 ≤ ω) :
    AmpLE (L := Fin (lenG gl r + 2)) (goodPaths (gcons gl.get) (gmag gl.get) (Fac.depth r))
      (fun j => if (wordProg gl r).injKind j = true then ω else c)
      ((1 + c) ^ (lenG gl r + 2) * (1 + malCost r ω) ^ gl.length - 1) := by
  intro V _ _ W hW
  have hρ : (fun j => if (wordProg gl r).injKind j = true then ω else c) =
      fun j : Fin _ => if (kindOfList (.inr none) (progKs (gword gl r)
        (leafSet (gcons gl.get) (gmag gl.get) (Fac.depth r))) j).IsInj then ω else c := by
    funext j
    exact if_congr decide_eq_true_iff rfl rfl
  rw [hρ] at hW
  have h0 := malCost_nonneg r hω
  exact (ampLE_goodPaths _ _ r hc hω V W hW).trans (sub_le_sub_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith) (card_TIdx_le gl.get)) (by positivity)) _)

/-- **The program of a Clifford + `T` word under coherent faults**: with the rate `ω` at the
injections and `c` at the other locations, the good fault paths have the outcome law of the word,
the bad ones the total amplitude `(1 + c) ^ N (1 + malCost r ω) ^ k - 1`, for a word of `k` gates
and a program of `N` locations. -/
theorem sharpClose_wordProg (gl : List (RGate ι)) (r : ℕ) {c ω : ℝ} (hc : 0 ≤ c) (hω : 0 ≤ ω) :
    (wordProg gl r).SharpClose (fun j => if (wordProg gl r).injKind j = true then ω else c)
      (wordLaw gl) ((1 + c) ^ (lenG gl r + 2) * (1 + malCost r ω) ^ gl.length - 1) :=
  ⟨_, sharpOn_wordProg gl r, ampLE_wordProg gl r hc hω⟩

end Word

end FProg

end MemTower

end HilbertMB
