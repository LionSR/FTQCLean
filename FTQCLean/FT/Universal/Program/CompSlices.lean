/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.Program.Slices
import FTQCLean.FT.Universal.Schedule.LinComp

/-!
# The state of the consumer at a cut of the program of a composite

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.1 and
Sections 13.4 and 15.8.3. Factories of magic states feed a consumer whose outcomes choose its later
operations (`DistillTower.comp`). Its program on qubits runs the resets of the qubits and the
translations of the locations in their time steps. Cut the program before the step `2 i + 2`: the
resets before the cut and the locations of the steps before `i` have run.

Let `X` be a set of qubits of the consumer that are ready at the cut: the qubits that are not magic
have been reset to `|0⟩`, and the factories of the magic qubits of `X` have run, on leaves without
faults in a malignant set. Let every location of the consumer before `i` act on qubits of `X`, and
let the preparations of the consumer be on qubits that are not magic and that no earlier location
touches (Definition 10.1, item 1). Then every run of the prefix with the outcomes `o`, from every
initial state, has its slices along `X` proportional to one vector of the qubits of `X`: the
consumer before `i` on the branch of the outcomes `o`, applied to `|T⟩` on the magic qubits and
`|0⟩` on the others (`FProg.mulVec_mem_sliceSub_prefix`). The rest of the qubits, the factories
that have not finished included, is junk.

## Main definitions

* `FProg.consV`: the branch of the consumer before the step `i` for the outcomes `o`.
* `FProg.consPre`: the Kraus operator of the consumer before the step `i` on a branch.
* `FProg.preVec`: the vector of the qubits of `X` at the cut.

## Main statements

* `FProg.isSupportedOn_skprod`: the Kraus operator of a list of locations acts on their qubits.
* `FProg.brKS_filter_mulVec`: a sublist of the program of the composite runs the factories, then
  the consumer.
* `FProg.mulVec_mem_sliceSub_prefix`: **the slices of the runs of the prefix along `X`.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.1, Sections 13.4 and 15.8.3.
-/

open Finset Matrix

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC BlockCode

namespace FProg

open CSSTower HTower STower MTower MInj SteaneCh DistillTower DistillCircuit Kit

/-! ### The operators of locations act on their qubits -/

section Supp

variable {Q : Type} [Fintype Q] [DecidableEq Q]

omit [Fintype Q] [DecidableEq Q] in
/-- A matrix acting only on the qubits of `S` is supported on `S`. -/
theorem isSupportedOn_of_isLocalMat {S : Finset Q} {M : Matrix (Q → F2) (Q → F2) ℂ}
    (h : QCoh.IsLocalMat S M) : M.IsSupportedOn (X := fun _ : Q => F2) S := by
  refine ⟨h.1, fun σ τ σ' τ' h1 h2 h3 h4 => ?_⟩
  set z : Q → F2 := σ + σ' with hz
  have hzS : ∀ q ∈ S, z q = 0 := fun q hq => by
    rw [hz, Pi.add_apply, h1 q hq, CharTwo.add_self_eq_zero]
  have e1 : σ + z = σ' := by
    funext q
    rw [hz, Pi.add_apply, Pi.add_apply, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  have e2 : τ + z = τ' := by
    funext q
    by_cases hq : q ∈ S
    · rw [Pi.add_apply, hzS q hq, add_zero, h2 q hq]
    · rw [Pi.add_apply, hz, Pi.add_apply, ← h3 q hq, ← add_assoc, CharTwo.add_self_eq_zero,
        zero_add, h4 q hq]
  rw [← e1, ← e2, h.2 σ τ z hzS]

omit [Fintype Q] in
/-- The qubits of a location. -/
theorem opSupp_subset {op : Op Q} {S : Finset Q} (h : ∀ q ∈ op.supp, q ∈ S) :
    QCoh.opSupp op ⊆ S := by
  cases op <;> simp_all [QCoh.opSupp, Op.supp, Finset.insert_subset_iff]

/-- **The Kraus operator of a list of locations without fault acts on their qubits.** -/
theorem isSupportedOn_skprod {L : Type} (β had ph dg : L → Bool) (m : L → Bool) {S : Finset Q} :
    ∀ P : List (L × Op Q), (∀ x ∈ P, ∀ q ∈ x.2.supp, q ∈ S) →
      (skprod β had ph dg 0 P m).IsSupportedOn (X := fun _ : Q => F2) S := by
  intro P
  induction P using List.reverseRecOn with
  | nil => exact fun _ => Matrix.isSupportedOn_one S
  | append_singleton P x ih =>
    intro h
    rw [skprod_snoc]
    exact ((isSupportedOn_of_isLocalMat (QCoh.isLocalMat_skraus _ _ _ _ x.2 _)).mono
      (opSupp_subset (h x (List.mem_append_right _ (List.mem_singleton_self _))))).mul
      (ih fun y hy => h y (List.mem_append_left _ hy))

/-- The Kraus operator of a list of locations reads the branch only at their labels. -/
theorem skprod_congr {L : Type} (β had ph dg : L → Bool) (F : L → Fault) {m m' : L → Bool} :
    ∀ P : List (L × Op Q), (∀ x ∈ P, m x.1 = m' x.1) →
      skprod β had ph dg F P m = skprod β had ph dg F P m' := fun P h =>
  List.foldl_ext _ _ _ fun M x hx => by rw [h x hx]

/-- **A branch with the outcome `1` at a location that is not a measurement vanishes**: on a gate
the Kraus operator is `0`, and a preparation that no earlier location touches finds its qubit in
`|0⟩`. -/
theorem skprod_mulVec_eq_zero {L : Type} (β had ph dg : L → Bool) (m : L → Bool)
    {P : List (L × Op Q)} (hβ : ∀ x ∈ P, β x.1 = false)
    (hfresh : P.Pairwise fun y x => ∀ q, x.2 = .prep q → q ∉ y.2.supp)
    {x : L × Op Q} (hx : x ∈ P) (hm : m x.1 = true) (hxm : isMeas x.2 = false)
    {w : (Q → F2) → ℂ} (hw : ∀ q, x.2 = .prep q → ZeroAt w q) :
    skprod β had ph dg 0 P m *ᵥ w = 0 := by
  have hβx := hβ x hx
  obtain ⟨P₁, P₂, rfl⟩ := List.append_of_mem hx
  have hP₁ : ∀ y ∈ P₁, ∀ q, x.2 = .prep q → q ∉ y.2.supp := fun y hy q hq =>
    (List.pairwise_append.1 hfresh).2.2 y hy x List.mem_cons_self q hq
  rw [skprod_append_mulVec, skprod_cons_mulVec]
  suffices h : skraus (β x.1) (had x.1) (ph x.1) (dg x.1) x.2 ((0 : L → Fault) x.1) (m x.1) *ᵥ
      (skprod β had ph dg 0 P₁ m *ᵥ w) = 0 by
    rw [h, mulVec_zero]
  obtain ⟨l, op⟩ := x
  simp only at hβx hm hxm hP₁ hw ⊢
  rw [hβx, hm, Pi.zero_apply]
  cases op with
  | prep q =>
    have hS : (skprod β had ph dg 0 P₁ m).IsSupportedOn (X := fun _ : Q => F2)
        (P₁.flatMap fun y => y.2.supp).toFinset :=
      isSupportedOn_skprod β had ph dg m P₁ fun y hy q' hq' =>
        List.mem_toFinset.2 (List.mem_flatMap.2 ⟨y, hy, hq'⟩)
    have hq : q ∉ (P₁.flatMap fun y => y.2.supp).toFinset := fun h => by
      obtain ⟨y, hy, hq'⟩ := List.mem_flatMap.1 (List.mem_toFinset.1 h)
      exact hP₁ y hy q rfl hq'
    have hz := zeroAt_mulVec hS hq (hw q rfl)
    have e : skraus false (had l) (ph l) (dg l) (.prep q) 0 true =
        baseKraus false (.prep q) true := by
      simp only [skraus, hkraus, faultX_zero, faultZ_zero, toF_zero, CSSTower.pmat_zero_zero,
          one_mul,
        baseH]
    rw [e, baseKraus_prep_mulVec]
    funext s
    rw [place1_mulVec_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun z _ => ?_
    have hk := Matrix.single_zero_one_apply
    rw [hk]
    split_ifs with h
    · rw [hz _ (by rw [Function.update_self, h.2]; decide), mul_zero]
    · rw [zero_mul]
  | cnot a c hac =>
    simp [skraus, hkraus, baseH, baseKraus]
  | meas q => exact absurd hxm (by simp [isMeas])
  | wait q =>
    simp only [skraus, hkraus, faultX_zero, faultZ_zero, toF_zero, CSSTower.pmat_zero_zero, one_mul,
      baseH, baseKraus]
    split_ifs <;> simp

end Supp

/-! ### Lifts of operators and vectors -/

section Lift

variable {Q Q₀ : Type} [Fintype Q] [DecidableEq Q] [Fintype Q₀] [DecidableEq Q₀]

omit [DecidableEq Q₀] in
/-- **`K ⊗ 1` is supported on the image of the support of `K`.** -/
theorem isSupportedOn_liftM {g : Q₀ → Q} (hg : Function.Injective g)
    {K : Matrix (Q₀ → F2) (Q₀ → F2) ℂ} {S : Finset Q₀}
    (hK : K.IsSupportedOn (X := fun _ : Q₀ => F2) S) :
    (liftM g K).IsSupportedOn (X := fun _ : Q => F2) (S.map ⟨g, hg⟩) := by
  have hm : ∀ u, g u ∈ S.map ⟨g, hg⟩ ↔ u ∈ S := fun u => by
    simp
  refine ⟨fun σ τ ⟨v, hv, hne⟩ => ?_, fun σ τ σ' τ' h1 h2 h3 h4 => ?_⟩
  · simp only [DistillTower.liftM, Matrix.of_apply]
    split_ifs with hoff
    · by_cases hr : ∃ u, g u = v
      · obtain ⟨u, rfl⟩ := hr
        exact hK.1 _ _ ⟨u, fun hu => hv ((hm u).2 hu), hne⟩
      · exact absurd (hoff v fun u e => hr ⟨u, e⟩) hne
    · rfl
  · have ho : ∀ {a b : Q → F2}, (∀ v ∉ S.map ⟨g, hg⟩, a v = b v) → F2.EqOffRange g a b :=
      fun h v hv => h v fun hm' => by
        obtain ⟨u, -, rfl⟩ := Finset.mem_map.1 hm'
        exact hv u rfl
    simp only [DistillTower.liftM, Matrix.of_apply, ho h3, ho h4, ↓reduceIte]
    exact hK.2 _ _ _ _ (fun u hu => h1 _ ((hm u).2 hu)) (fun u hu => h2 _ ((hm u).2 hu))
      (fun u hu => h3 _ fun h => hu ((hm u).1 h)) (fun u hu => h4 _ fun h => hu ((hm u).1 h))

omit [Fintype Q] [DecidableEq Q] [Fintype Q₀] [DecidableEq Q₀] in
/-- The slices at a configuration of the other qubits keep `|0⟩`. -/
theorem zeroAt_elim {y : (Q ⊕ Q₀ → F2) → ℂ} {q : Q} (h : ZeroAt y (.inl q)) (c : Q₀ → F2) :
    ZeroAt (fun σ => y (Sum.elim σ c)) q :=
  fun _ hσ => h _ hσ

omit [Fintype Q] [Fintype Q₀] in
/-- The slices at a configuration of the other qubits keep `|T⟩`. -/
theorem facT_elim {y : (Q ⊕ Q₀ → F2) → ℂ} {q : Q} (h : FacT y (.inl q)) (c : Q₀ → F2) :
    FacT (fun σ => y (Sum.elim σ c)) q := fun σ => by
  have := h (Sum.elim σ c)
  rwa [Sum.update_elim_inl, Sum.update_elim_inl] at this

/-- **`K ⊗ 1` kills a vector whose slices `K` kills.** -/
theorem liftM_mulVec_eq_zero {g : Q₀ → Q} (hg : Function.Injective g)
    {K : Matrix (Q₀ → F2) (Q₀ → F2) ℂ} {v : (Q → F2) → ℂ}
    (h : ∀ σ, K *ᵥ (fun u => v (Function.extend g u σ)) = 0) : liftM g K *ᵥ v = 0 := by
  funext σ
  rw [liftM_mulVec hg, Pi.zero_apply]
  have := congrFun (h σ) (σ ∘ g)
  simpa [mulVec, dotProduct] using this

omit [Fintype Q] [DecidableEq Q] [Fintype Q₀] [DecidableEq Q₀] in
/-- The slices of a vector keep `|0⟩`. -/
theorem zeroAt_extend {g : Q₀ → Q} (hg : Function.Injective g) {v : (Q → F2) → ℂ} {q : Q₀}
    (h : ZeroAt v (g q)) (σ : Q → F2) : ZeroAt (fun u => v (Function.extend g u σ)) q :=
  fun τ hτ => h _ (by rwa [hg.extend_apply])

end Lift

variable {Out : Type}

section LiftR

variable (A : FCircuit Out)

/-- **An operator on the qubits of the circuit acts on the vector of the circuit.** -/
theorem liftR_mulVec (c : Option A.C.L → F2) (K : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ)
    (w : (A.C.Q → F2) → ℂ) : liftR A c (K *ᵥ w) = liftM Sum.inl K *ᵥ liftR A c w := by
  funext τ
  rw [liftM_mulVec Sum.inl_injective]
  have e1 : ∀ u : A.C.Q → F2, Function.extend Sum.inl u τ ∘ Sum.inr = τ ∘ Sum.inr := fun u => by
    funext z
    exact Function.extend_apply' _ _ _ fun ⟨q, e⟩ => Sum.inl_ne_inr e
  simp only [liftR, e1, Function.extend_comp Sum.inl_injective]
  split_ifs
  · rfl
  · simp

theorem liftR_zero (c : Option A.C.L → F2) : liftR A c 0 = 0 := by
  funext τ
  simp [liftR]

variable {A}

/-- The vector of the circuit keeps `|0⟩`. -/
theorem zeroAt_liftR {c : Option A.C.L → F2} {w : (A.C.Q → F2) → ℂ} {q : A.C.Q}
    (h : ZeroAt w q) : ZeroAt (liftR A c w) (.inl q) := fun τ hτ => by
  simp only [liftR]
  split_ifs
  · exact h _ hτ
  · rfl

/-- The vector of the circuit keeps `|T⟩`. -/
theorem facT_liftR {c : Option A.C.L → F2} {w : (A.C.Q → F2) → ℂ} {q : A.C.Q} (h : FacT w q) :
    FacT (liftR A c w) (.inl q) := fun τ => by
  have e1 : ∀ a, Function.update τ (Sum.inl q) a ∘ Sum.inr = τ ∘ Sum.inr := fun a =>
    Function.update_comp_eq_of_forall_ne _ _ fun _ => Sum.inr_ne_inl
  have e2 : ∀ a, Function.update τ (Sum.inl q) a ∘ Sum.inl = Function.update (τ ∘ Sum.inl) q a :=
    fun a => Function.update_comp_eq_of_injective _ Sum.inl_injective _ _
  simp only [liftR, e1, e2]
  split_ifs
  · exact h _
  · simp

end LiftR

/-- The block on `X` of an operator applied to `|T⟩` on the qubits of `X ∩ T` and `|0⟩` on the
other qubits of `X`. -/
noncomputable def blockZt {V : Type} [DecidableEq V] [Fintype V] (X T : Finset V)
    (N : Matrix (V → F2) (V → F2) ℂ) : ({v // v ∈ X} → F2) → ℂ :=
  blockX X N *ᵥ zt X T

/-! ### Factories that have finished -/

/-- **Copies of a factory on disjoint qubits, some of which have run**: each copy that has run on
good leaves outputs `|T⟩`. -/
theorem seq_facT_of {J Q : Type} [Fintype Q] [DecidableEq Q] (F : Fac) (g : J → F.Q → Q)
    (hg : ∀ j, Function.Injective (g j)) (hd : ∀ j j' a b, g j a = g j' b → j = j')
    (B : J → Finset F.Lv) (G : J → Prop) (K : J → Matrix (F.Q → F2) (F.Q → F2) ℂ)
    (hK : ∀ j, G j → ∃ mj, K j = F.kraus mj) :
    ∀ (js : List J), js.Nodup → ∀ v, (∀ j ∈ js, G j → ∀ x, x ∉ B j → FacT v (g j (F.leaf x))) →
      ∀ j ∈ js, G j → (∀ S ∈ F.mal, ¬ S ⊆ B j) →
        FacT (js.foldl (fun v j => liftM (g j) (K j) *ᵥ v) v) (g j F.out)
  | [], _, _, _, j, hj, _, _ => absurd hj List.not_mem_nil
  | j0 :: js, hn, v, hv, j, hj, hG, hgood => by
    rw [List.nodup_cons] at hn
    rw [List.foldl_cons]
    have hv1 : ∀ j' ∈ js, G j' → ∀ x, x ∉ B j' →
        FacT (liftM (g j0) (K j0) *ᵥ v) (g j' (F.leaf x)) := by
      intro j' hj' hG' x hx
      refine facT_liftM_of_ne (hg j0) (fun a e => ?_) _
        (hv j' (List.mem_cons_of_mem _ hj') hG' x hx)
      exact hn.1 (hd j0 j' a _ e ▸ hj')
    rcases List.mem_cons.mp hj with rfl | hj
    · refine foldl_facT_of_ne g hg K js (fun j' hj' a e => ?_) _ ?_
      · exact hn.1 (hd j' j a _ e ▸ hj')
      · obtain ⟨mj, hmj⟩ := hK j hG
        rw [hmj]
        refine facT_liftM_out (hg j) F.out _ v fun σ => ?_
        exact F.output (B j) hgood _ (fun x hx => facT_slice (hg j)
          (hv j List.mem_cons_self hG x hx) σ) mj
    · exact seq_facT_of F g hg hd B G K hK js hn.2 _ hv1 j hj hG hgood

/-! ### Sublists of the program of the composite -/

section Comp

variable {Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MInj.MagicIn A Rm)
  (F : Fac)

/-- **The record of a branch of a sublist of the program of the composite.** -/
noncomputable abbrev compR (p : (Rm × F.L) ⊕ A.C.L → Bool) (m : (Rm × F.L) ⊕ A.C.L → Bool) :
    (Rm × F.L) ⊕ A.C.L → Bool :=
  qrec (compC A M F).basis 0 ((compProg A M F).filter fun x => p x.1) m

/-- **A sublist of the program of the composite runs the factories, then the consumer**, each on
the records of the sublist. -/
theorem brKS_filter_mulVec (p m : (Rm × F.L) ⊕ A.C.L → Bool)
    (ψ : (A.C.Q ⊕ (Rm × F.Q) → F2) → ℂ) :
    brKS (comp A M F) ((compProg A M F).filter fun x => p x.1) m *ᵥ ψ =
      liftM Sum.inl (skprod A.C.basis (A.had (compR A M F p m ∘ Sum.inr))
        (A.ph (compR A M F p m ∘ Sum.inr)) A.C.dg 0 (A.C.prog.filter fun x => p (.inr x.1))
          (m ∘ Sum.inr)) *ᵥ
      (List.finRange (Fintype.card Rm)).foldl (fun w k =>
        liftM (gr A M F ((eR (Rm := Rm)).symm k)) (skprod (fun _ => false) F.had
          (F.ph fun l => compR A M F p m (.inl ((eR (Rm := Rm)).symm k, l))) F.dg 0
          (F.prog.filter fun x => p (.inl ((eR (Rm := Rm)).symm k, x.1)))
          fun l => m (.inl ((eR (Rm := Rm)).symm k, l))) *ᵥ w) ψ := by
  set R := compR A M F p m with hR
  have hblk : ∀ k, skprod (compC A M F).basis (compHad A F R) (compPh A F R) (compC A M F).dg 0
      ((facBlk A M F k).filter fun x => p x.1) m = liftM (gr A M F ((eR (Rm := Rm)).symm k))
        (skprod (fun _ => false) F.had (F.ph fun l => R (.inl ((eR (Rm := Rm)).symm k, l))) F.dg 0
          (F.prog.filter fun x => p (.inl ((eR (Rm := Rm)).symm k, x.1)))
          fun l => m (.inl ((eR (Rm := Rm)).symm k, l))) := by
    intro k
    have e : (facBlk A M F k).filter (fun x => p x.1) =
        ((F.prog.filter fun x => p (.inl ((eR (Rm := Rm)).symm k, x.1))).map fun x =>
          (x.1, x.2.map (gr A M F ((eR (Rm := Rm)).symm k)) (gr_injective A M F _))).map
            fun x => ((Sum.inl ((eR (Rm := Rm)).symm k, x.1) : (Rm × F.L) ⊕ A.C.L), x.2) := by
      simp [facBlk, List.filter_map, List.map_map, Function.comp_def]
    rw [e, skprod_mapL (fun l => (Sum.inl ((eR (Rm := Rm)).symm k, l) : (Rm × F.L) ⊕ A.C.L)),
      liftM_skprod (gr_injective A M F _)]
    rfl
  have hcons : skprod (compC A M F).basis (compHad A F R) (compPh A F R) (compC A M F).dg 0
      ((consBlk (Rm := Rm) A F).filter fun x => p x.1) m =
        liftM Sum.inl (skprod A.C.basis (A.had (R ∘ Sum.inr)) (A.ph (R ∘ Sum.inr)) A.C.dg 0
          (A.C.prog.filter fun x => p (.inr x.1)) (m ∘ Sum.inr)) := by
    have e : (consBlk (Rm := Rm) A F).filter (fun x => p x.1) =
        ((A.C.prog.filter fun x => p (.inr x.1)).map fun x => (x.1, x.2.map Sum.inl
          Sum.inl_injective)).map fun x => ((Sum.inr x.1 : (Rm × F.L) ⊕ A.C.L), x.2) := by
      simp [consBlk, List.filter_map, List.map_map, Function.comp_def]
    rw [e, skprod_mapL Sum.inr, liftM_skprod Sum.inl_injective]
    rfl
  change skprod (compC A M F).basis (compHad A F R) (compPh A F R) (compC A M F).dg 0
    ((compProg A M F).filter fun x => p x.1) m *ᵥ ψ = _
  rw [compProg, List.filter_append, List.filter_flatMap, skprod_append_mulVec,
    skprod_flatMap_mulVec, hcons]
  simp only [hblk]

/-- The measurements of the consumer in a sublist of the program of the composite. -/
theorem any_filter_inr (p : (Rm × F.L) ⊕ A.C.L → Bool) (l : A.C.L) :
    (((compProg A M F).filter fun x => p x.1).any fun x => decide (x.1 = .inr l) && isMeas x.2) =
      (p (.inr l) && A.C.prog.any fun x => decide (x.1 = l) && isMeas x.2) := by
  rw [Bool.eq_iff_iff, any_meas_iff, Bool.and_eq_true, any_meas_iff]
  constructor
  · rintro ⟨op, hop, hm⟩
    obtain ⟨hop, hp⟩ := List.mem_filter.1 hop
    rcases DistillTower.mem_compProg hop with ⟨r, y, -, he⟩ | ⟨y, hy, he⟩
    · simp at he
    · simp only [Prod.mk.injEq, Sum.inr.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨hp, y.2, hy, by rwa [HTower.isMeas_map] at hm⟩
  · rintro ⟨hp, op, hop, hm⟩
    exact ⟨_, List.mem_filter.2 ⟨mem_consBlk A M F hop, hp⟩, by rwa [HTower.isMeas_map]⟩

/-- The measurements of a factory that has run in a sublist of the program of the composite. -/
theorem any_filter_inl (p : (Rm × F.L) ⊕ A.C.L → Bool) (r : Rm) (l : F.L)
    (hp : ∀ l', p (.inl (r, l')) = true) :
    (((compProg A M F).filter fun x => p x.1).any fun x =>
      decide (x.1 = .inl (r, l)) && isMeas x.2) =
        F.prog.any fun x => decide (x.1 = l) && isMeas x.2 := by
  rw [Bool.eq_iff_iff, any_meas_iff, any_meas_iff]
  constructor
  · rintro ⟨op, hop, hm⟩
    rcases DistillTower.mem_compProg (List.mem_filter.1 hop).1 with ⟨r', y, hy, he⟩ | ⟨y, -, he⟩
    · simp only [Prod.mk.injEq, Sum.inl.injEq] at he
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
      exact ⟨y.2, hy, by rwa [HTower.isMeas_map] at hm⟩
    · simp at he
  · rintro ⟨op, hop, hm⟩
    exact ⟨_, List.mem_filter.2 ⟨mem_facBlk A M F hop, hp l⟩, by rwa [HTower.isMeas_map]⟩

/-! ### The consumer at a cut -/

/-- The qubits `X` of the consumer as qubits of the program of the composite. -/
def compX (X : Finset A.C.Q) : Finset (UQ (comp A M F)) :=
  (X.map ⟨Sum.inl, Sum.inl_injective⟩).map ⟨Sum.inl, Sum.inl_injective⟩

/-- The magic qubits of the consumer as qubits of the program of the composite. -/
noncomputable def compT : Finset (UQ (comp A M F)) :=
  univ.image fun r => (Sum.inl (Sum.inl (M.ι r)) : UQ (comp A M F))

/-- **The branch of the consumer before the step `i` for the outcomes `o`**: the outcome of every
measurement of the consumer before `i`, `0` elsewhere. -/
def consV (θ : (comp A M F).C.L → ℕ) (i : ℕ) (o : (comp A M F).C.L → F2) : A.C.L → Bool :=
  fun l => (decide (θ (.inr l) < i) && A.C.prog.any fun x => decide (x.1 = l) && isMeas x.2) &&
    decide (o (.inr l) = 1)

/-- **The Kraus operator of the consumer before the step `i` on the branch `v`.** -/
noncomputable def consPre (θ : (comp A M F).C.L → ℕ) (i : ℕ) (v : A.C.L → Bool) :
    Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ :=
  skprod A.C.basis (A.had v) (A.ph v) A.C.dg 0
    (A.C.prog.filter fun x => decide (θ (.inr x.1) < i)) v

/-- **The vector of the qubits of `X` at the cut before the step `i` on the branch `v`**: the
consumer before `i` applied to `|T⟩` on the magic qubits and `|0⟩` on the other qubits of `X`. -/
noncomputable def preVec (X : Finset A.C.Q) (θ : (comp A M F).C.L → ℕ) (i : ℕ)
    (v : A.C.L → Bool) : ({u // u ∈ compX A M F X} → F2) → ℂ :=
  blockZt (compX A M F X) (compT A M F) (liftM Sum.inl (liftM Sum.inl (consPre A M F θ i v)))

/-- **The slices of the runs of the prefix of the program of a composite along the qubits `X`**
(Gottesman, Definition 10.1 and Sections 13.4, 15.8.3). The program is cut before the step
`2 i + 2`; the faults are at injections. Let the qubits of `X` that are not magic be reset to `|0⟩`
before the cut, let the factory of every magic qubit of `X` have run before `i` on leaves reset
before the cut whose faulty ones contain no malignant set, let the locations of the consumer before
`i` act on `X`, and let the preparations of the consumer be on qubits that are not magic and that
no earlier location touches. Then every run of the prefix with the outcomes `o` maps every vector to
one whose slices along `X` are multiples of `preVec`, on the branch `consV` of the outcomes. -/
theorem mulVec_mem_sliceSub_prefix (hP : Plain (comp A M F)) (J : Finset (comp A M F).C.Q)
    (θ : (comp A M F).C.L → ℕ) (i : ℕ) (Fl : UQ (comp A M F) → Prop) [DecidablePred Fl]
    (hFl : ∀ u, Fl u → u ∈ J.map ⟨Sum.inl, Sum.inl_injective⟩) (X : Finset A.C.Q)
    (hX0 : ∀ q ∈ X, (∀ r, M.ι r ≠ q) → (Sum.inl q : (comp A M F).C.Q) ∉ J ∧
      resetT (comp A M F) θ (.inl (.inl q)) < 2 * i + 2)
    (hXT : ∀ r, M.ι r ∈ X → (∀ l, θ (.inl (r, l)) < i) ∧
      (∀ x, leafQ A M F (r, x) ∈ J ∧
        resetT (comp A M F) θ (.inl (leafQ A M F (r, x))) < 2 * i + 2) ∧
      ∀ S ∈ F.mal, ¬ S ⊆ univ.filter fun x => Fl (.inl (leafQ A M F (r, x))))
    (hcons : ∀ x ∈ A.C.prog, θ (.inr x.1) < i → ∀ q ∈ x.2.supp, q ∈ X)
    (hfresh : A.C.prog.Pairwise fun y x => ∀ q, x.2 = .prep q → q ∉ y.2.supp)
    (hprep : ∀ x ∈ A.C.prog, ∀ q, x.2 = .prep q → ∀ r, M.ι r ≠ q)
    (o : (comp A M F).C.L → F2) {N : Matrix (UQ (comp A M F) → F2) (UQ (comp A M F) → F2) ℂ}
    (hN : N ∈ runOps (((comp A M F).C.prog.filter fun x => decide (θ x.1 < i)).flatMap
      (trSteps (comp A M F) o)) 0 * runOps (resetSteps (comp A M F) J θ (2 * i + 2) Fl) 0)
    (y : (UQ (comp A M F) → F2) → ℂ) :
    N *ᵥ y ∈ sliceSub (splitX (compX A M F X)) (ℂ ∙ preVec A M F X θ i (consV A M F θ i o)) := by
  set P := (compProg A M F).filter fun x => decide (θ x.1 < i) with hPdef
  set Pc := A.C.prog.filter fun x => decide (θ (.inr x.1) < i) with hPc
  have hndP : (P.map Prod.fst).Nodup :=
    List.Nodup.sublist (List.filter_sublist.map _) (compProg_nodup A M F)
  refine Submodule.mul_induction_on hN (fun Nb hb Nr hr => ?_) fun N N' h h' => ?_
  swap
  · rw [add_mulVec]
    exact Submodule.add_mem _ h h'
  rw [← mulVec_mulVec]
  obtain ⟨h0, hT⟩ := runOps_resetSteps (comp A M F) J θ (2 * i + 2) Fl hFl hr y
  refine runOps_trSteps_mem hP o hndP ((compProg_sorted A M F).sublist List.filter_sublist)
    (fun x hx => h0 _ ?_ (by simp)) (fun c hc => ?_) hb
  · have := (List.mem_filter.1 hx).2
    simp only [decide_eq_true_eq] at this
    simp only [resetT]
    omega
  rw [brSpan, Submodule.span_le]
  rintro _ ⟨m, hm, rfl⟩
  set ψ : ((comp A M F).C.Q → F2) → ℂ := fun σ => (Nr *ᵥ y) (Sum.elim σ c) with hψ
  set p : (Rm × F.L) ⊕ A.C.L → Bool := fun l => decide (θ l < i) with hp
  have hndP' : (((compProg A M F).filter fun x => p x.1).map Prod.fst).Nodup := hndP
  set R := compR A M F p m with hR
  have hb := brKS_filter_mulVec A M F p m ψ
  rw [← hR] at hb
  change brKS (comp A M F) P m *ᵥ ψ = _ at hb
  set wf := (List.finRange (Fintype.card Rm)).foldl (fun w k =>
    liftM (gr A M F ((eR (Rm := Rm)).symm k)) (skprod (fun _ => false) F.had
      (F.ph fun l => R (.inl ((eR (Rm := Rm)).symm k, l))) F.dg 0
      (F.prog.filter fun x => p (.inl ((eR (Rm := Rm)).symm k, x.1)))
      fun l => m (.inl ((eR (Rm := Rm)).symm k, l))) *ᵥ w) ψ with hwf
  -- the qubits of `X` after the factories
  have hz : ∀ q ∈ X, (∀ r, M.ι r ≠ q) → ZeroAt wf (.inl q) := fun q hq hq' =>
    foldl_zeroAt _ (fun k => gr_injective A M F _) _ _
      (fun k _ a => gr_ne_inl A M F hq') ψ
      (zeroAt_elim (h0 _ (hX0 q hq hq').2 (by simpa using (hX0 q hq hq').1)) c)
  have hfT : ∀ r, M.ι r ∈ X → FacT wf (.inl (M.ι r)) := fun r hr => by
    have h := seq_facT_of F (fun k => gr A M F ((eR (Rm := Rm)).symm k))
      (fun k => gr_injective A M F _)
      (fun k k' a b e => (eR (Rm := Rm)).symm.injective (gr_eq_imp A M F e))
      (fun k => univ.filter fun x => Fl (.inl (leafQ A M F ((eR (Rm := Rm)).symm k, x))))
      (fun k => M.ι ((eR (Rm := Rm)).symm k) ∈ X)
      (fun k => skprod (fun _ => false) F.had
        (F.ph fun l => R (.inl ((eR (Rm := Rm)).symm k, l))) F.dg 0
        (F.prog.filter fun x => p (.inl ((eR (Rm := Rm)).symm k, x.1)))
        fun l => m (.inl ((eR (Rm := Rm)).symm k, l)))
      (fun k hk => ⟨fun l => m (.inl ((eR (Rm := Rm)).symm k, l)), by
        have hall : ∀ l, p (.inl ((eR (Rm := Rm)).symm k, l)) = true := fun l => by
          simpa [hp] using (hXT _ hk).1 l
        rw [List.filter_eq_self.2 fun x _ => hall x.1]
        have hrec : (fun l => R (.inl ((eR (Rm := Rm)).symm k, l))) =
            qrec (fun _ => false) 0 F.prog fun l => m (.inl ((eR (Rm := Rm)).symm k, l)) := by
          funext l
          rw [hR, compR, qrec_zero _ _ hndP', qrec_zero _ _ F.nodup,
            any_filter_inl A M F p _ l hall]
        rw [hrec]
        rfl⟩)
      (List.finRange _) (List.nodup_finRange _) ψ
      (fun k _ hk x hx => facT_elim (hT _ ((hXT _ hk).2.1 x).2
        (by simpa using ((hXT _ hk).2.1 x).1) (by simpa using hx)) c)
      (eR r) (List.mem_finRange _) (by rw [Equiv.symm_apply_apply]; exact hr)
      (by rw [Equiv.symm_apply_apply]; exact (hXT r hr).2.2)
    rw [Equiv.symm_apply_apply, gr_out] at h
    exact h
  -- the record of the consumer is the branch `consV`
  set v := consV A M F θ i o with hv
  have hK : ∀ l, (decide (θ (.inr l) < i) &&
      A.C.prog.any fun x => decide (x.1 = l) && isMeas x.2) = true →
      m (.inr l) = decide (o (.inr l) = 1) := by
    intro l hl
    rw [Bool.and_eq_true, decide_eq_true_eq, any_meas_iff] at hl
    obtain ⟨hθ, op, hop, hmeas⟩ := hl
    have h1 := hm.2 _ (List.mem_filter.2 ⟨mem_consBlk A M F hop, by simpa using hθ⟩)
      (by rwa [HTower.isMeas_map])
    rw [← h1]
    cases m (.inr l) <;> simp [F2.ofBool]
  have hRv : R ∘ Sum.inr = v := by
    funext l
    rw [Function.comp_apply, hR, compR, qrec_zero _ _ hndP', any_filter_inr, hv, consV]
    cases hc : (decide (θ (.inr l) < i) && A.C.prog.any fun x => decide (x.1 = l) && isMeas x.2)
    · simp
    · simp [hK l hc]
  rw [hRv] at hb
  have hcX : ∀ x ∈ Pc, ∀ q ∈ x.2.supp, q ∈ X := fun x hx q hq =>
    hcons x (List.mem_filter.1 hx).1 (by simpa using (List.mem_filter.1 hx).2) q hq
  by_cases hgood : ∀ x ∈ Pc, m (.inr x.1) = v x.1
  · have hKc : skprod A.C.basis (A.had v) (A.ph v) A.C.dg 0 Pc (m ∘ Sum.inr) =
        consPre A M F θ i v := skprod_congr _ _ _ _ 0 Pc hgood
    rw [hb, hKc, liftR_mulVec]
    refine mulVec_mem_sliceSub _ (isSupportedOn_liftM Sum.inl_injective
      (isSupportedOn_liftM Sum.inl_injective (isSupportedOn_skprod _ _ _ _ v Pc hcX)))
      (mem_sliceSub_zt _ _ (fun u hu hT' => ?_) fun u hu hT' => ?_)
    · obtain ⟨q', hq', rfl⟩ := Finset.mem_map.1 hu
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 hq'
      refine zeroAt_liftR (hz q hq fun r e => hT' ?_)
      exact Finset.mem_image.2 ⟨r, Finset.mem_univ _, by simp [e]⟩
    · obtain ⟨q', hq', rfl⟩ := Finset.mem_map.1 hu
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 hq'
      obtain ⟨r, -, e⟩ := Finset.mem_image.1 hT'
      simp only [Function.Embedding.coeFn_mk, Sum.inl.injEq] at e
      subst e
      exact facT_liftR (hfT r hq)
  · push Not at hgood
    obtain ⟨x, hx, hne⟩ := hgood
    have hc : (decide (θ (.inr x.1) < i) &&
        A.C.prog.any fun y => decide (y.1 = x.1) && isMeas y.2) = false := by
      by_contra hc
      rw [Bool.not_eq_false] at hc
      refine hne ?_
      rw [hK x.1 hc, hv, consV, hc, Bool.true_and]
    have hmx : m (.inr x.1) = true := by
      have : v x.1 = false := by rw [hv, consV, hc, Bool.false_and]
      rw [this] at hne
      simpa using hne
    have hxm : isMeas x.2 = false := by
      by_contra h
      rw [Bool.not_eq_false] at h
      have hθ := (List.mem_filter.1 hx).2
      have : (A.C.prog.any fun y => decide (y.1 = x.1) && isMeas y.2) = true :=
        (any_meas_iff _ _).2 ⟨x.2, (List.mem_filter.1 hx).1, h⟩
      simp_all
    have h0' : brKS (comp A M F) P m *ᵥ ψ = 0 := by
      rw [hb]
      refine liftM_mulVec_eq_zero Sum.inl_injective fun σ => ?_
      refine skprod_mulVec_eq_zero _ _ _ _ (m ∘ Sum.inr) (fun y _ => hP.basis (.inr y.1))
        (hfresh.sublist List.filter_sublist) hx hmx hxm fun q hq => ?_
      have hqX : q ∈ X := hcX x hx q (by rw [hq]; simp [Op.supp])
      exact zeroAt_extend Sum.inl_injective
        (hz q hqX (hprep x (List.mem_filter.1 hx).1 q hq)) σ
    rw [h0', liftR_zero]
    exact Submodule.zero_mem _

end Comp

end FProg

end MemTower

end HilbertMB
