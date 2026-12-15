/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Hamiltonian.DistFine
import FTQCSkel.FT.Hamiltonian.DistGlue
import FTQCLean.FT.Hamiltonian.DistanceSupport

/-!
# The factories output `|T⟩` in every good slice

The good part of a slice of the scheduled tower of the composite circuit is a combination of
fault runs on good fault paths, tensored with bath vectors. Their decoded Gram forms are those of
the level `0`, with operators on the bad leaves of each run (`QHam.gram_leaf_jlevelW`). Neither
bad leaf set contains a malignant set of a factory.

So on every branch whose factory flags are read from its own record, every factory outputs
`|T⟩` (the field `output` of a factory, Section 13.4). Take the logical records that share the
factory part of the slice. On these records, the decoded law of the good part is the consumer's
law under the flags of the slice, times a weight. This is the factorization that the gluing
lemma `QHam.statDist_le_of_qlaw` needs.

## Main definitions

* `QHam.goodW A M F n Ω`: no malignant set of the composite lies in the level-`0` bad set of `Ω`.
* `QHam.NoMal F S`: the set `S` of raw magic qubits contains no malignant set of any factory.

## Main statements

* `QHam.exists_qlaw_factor`: the factorization of the slices.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Lemma 15.7 (p. 312); Sections 13.4-13.5 (distillation, malignant sets).
-/

open Matrix Finset

namespace QHam

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower

section Span

variable {X : Type} [Fintype X] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Gram form on a set of outcomes gives the operator form there**: if every pair of vectors
of `S` has a Gram form proportional to `P` on the outcomes of `T`, then on `T` every vector in
the span of the `ξ ⊗ h`, `ξ ∈ S`, has an outcome distribution proportional to `P`. -/
theorem factor_of_gram_on {Out : Type} [DecidableEq Out] (f : X → Out) {P : Out → ℝ}
    (T : Set Out) {S : Set (X → ℂ)}
    (hS : ∀ ξ ∈ S, ∀ ξ' ∈ S, ∃ c : ℂ, ∀ o ∈ T, gramQ f ξ ξ' o = c * P o)
    {v : StateSp X H} (hv : v ∈ Submodule.span ℂ {w | ∃ ξ ∈ S, ∃ h : H, w = tensV ξ h}) :
    ∃ κ : ℝ, ∀ o ∈ T, outDistQ f v o = κ * P o := by
  obtain ⟨n, ξ, h, hξ, rfl⟩ := exists_sum_tensV hv
  have hc : ∀ i j, ∃ c : ℂ, ∀ o ∈ T, gramQ f (ξ i) (ξ j) o = c * P o := fun i j =>
    hS _ (hξ i) _ (hξ j)
  choose c hc using hc
  refine ⟨(∑ i, ∑ j, inner ℂ (h i) (h j) * c i j).re, fun o ho => ?_⟩
  have e' : ((outDistQ f (∑ i, tensV (ξ i) (h i)) o : ℝ) : ℂ) =
      (∑ i, ∑ j, inner ℂ (h i) (h j) * c i j) * (P o : ℂ) := by
    rw [outDistQ_sum_tensV, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun j _ => by rw [hc i j o ho]; ring
  have := congrArg Complex.re e'
  rwa [Complex.ofReal_re, Complex.re_mul_ofReal] at this

end Span

section Runs

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]

/-- A fault run from a clear register vanishes at the registers with a set cell outside its
program. -/
theorem runF_cfgOf_apply_eq_zero (φ : (Q → F2) → ℂ) (P : List (L × CSSTower.Op Q))
    (N : L → Bool → Matrix (Q → F2) (Q → F2) ℂ) {c : L} (hc : c ∉ P.map Prod.fst)
    (p : Cfg L Q) (hp : p.1 c = true) : QRead.runF (QRead.cfgOf φ) P N p = 0 := by
  induction P using List.reverseRecOn generalizing p with
  | nil =>
    have hne : p.1 ≠ 0 := fun he => by simp [he] at hp
    simp [QRead.runF, QRead.cfgOf, hne]
  | append_singleton P x ih =>
    have hcx : c ≠ x.1 := fun he => hc (by simp [he])
    rw [QRead.runF_snoc, slotC]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [ih (fun h => hc (by simp [h])) _ (by
      change Function.update p.1 x.1 false c = true
      rwa [Function.update_of_ne hcx]), mul_zero]

end Runs

section Model

variable {Out : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The span of the fault runs from an input grows with the fault path. -/
theorem runSpanF_mono (D : STower.Circuit Out) {Φ Φ' : Finset D.L} (h : Φ ⊆ Φ')
    (ξ₀ : Cfg D.L D.Q → ℂ) (P : List (D.L × CSSTower.Op D.Q)) :
    QRead.runSpanF (H := H) D Φ ξ₀ P ≤ QRead.runSpanF D Φ' ξ₀ P :=
  Submodule.span_mono fun _ ⟨ξ, ⟨N, hN, hξ⟩, h₀, hw⟩ =>
    ⟨ξ, ⟨N, frames_mono D h hN, hξ⟩, h₀, hw⟩

/-- The combinations of fault runs from a clear register, tensored with bath vectors, vanish at
the registers with a set cell outside the program. -/
theorem apply_eq_zero_of_mem_runSpanF (D : STower.Circuit Out) {Φ : Finset D.L}
    (φ : (D.Q → F2) → ℂ) {P : List (D.L × CSSTower.Op D.Q)} {Ψ : StateSp (Cfg D.L D.Q) H}
    (hΨ : Ψ ∈ QRead.runSpanF (H := H) D Φ (QRead.cfgOf φ) P) {c : D.L}
    (hc : c ∉ P.map Prod.fst) (p : Cfg D.L D.Q) (hp : p.1 c = true) : Ψ p = 0 := by
  induction hΨ using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨_, ⟨N, -, rfl⟩, h, rfl⟩ := hv
    change QRead.runF (QRead.cfgOf φ) P N p • h = 0
    rw [runF_cfgOf_apply_eq_zero φ P N hc p hp, zero_smul]
  | zero => rfl
  | add v w _ _ hv hw => rw [PiLp.add_apply, hv, hw, add_zero]
  | smul a v _ hv => rw [PiLp.smul_apply, hv, smul_zero]

/-- A bath operator, with the identity on register and qubits, keeps the fault runs from an
input. -/
theorem qbOp_one_mem_runSpanF (D : STower.Circuit Out) {Φ : Finset D.L}
    {ξ₀ : Cfg D.L D.Q → ℂ} {P : List (D.L × CSSTower.Op D.Q)} (E : H →L[ℂ] H)
    {Ψ : StateSp (Cfg D.L D.Q) H} (hΨ : Ψ ∈ QRead.runSpanF (H := H) D Φ ξ₀ P) :
    qbOp D.L 1 E Ψ ∈ QRead.runSpanF (H := H) D Φ ξ₀ P := by
  refine map_mem_span (qbOp D.L 1 E).toLinearMap (fun w hw => ?_) hΨ
  obtain ⟨ξ, hξ, h, rfl⟩ := hw
  refine Submodule.subset_span ⟨ξ, hξ, E h, ?_⟩
  ext p
  change qbOp D.L 1 E (tensV ξ h) p = _
  rw [qbOp_one_apply, tensV_apply, tensV_apply, map_smul]

/-- **A product of location operators keeps the fault runs from an input**: if the labels of
`P ++ ys` are distinct, and every location of `ys` is a location of the circuit carrying its
ideal operator outside `Φ` and a local operator in `Φ`, the time-ordered product of the
locations of `ys`, with the identity on the bath, maps the combinations of fault runs of `P` to
those of `P ++ ys`. -/
theorem prod_slotOp_mem_runSpanF (D : STower.Circuit Out) {Φ : Finset D.L}
    (ξ₀ : Cfg D.L D.Q → ℂ) (N : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ) :
    ∀ (ys P : List (D.L × CSSTower.Op D.Q)), ((P ++ ys).map Prod.fst).Nodup →
      (∀ x ∈ ys, x ∈ D.prog) →
      (∀ x ∈ ys, (x.1 ∉ Φ → N x.1 = idealK D x) ∧
        (x.1 ∈ Φ → ∀ b, IsLocalMat (opSupp x.2) (N x.1 b))) →
      ∀ Ψ ∈ QRead.runSpanF (H := H) D Φ ξ₀ P,
        (ys.map fun x =>
            slotOp x.1 (N x.1) fun _ => ContinuousLinearMap.id ℂ H).reverse.prod Ψ ∈
          QRead.runSpanF (H := H) D Φ ξ₀ (P ++ ys) := by
  intro ys
  induction ys with
  | nil =>
    intro P _ _ _ Ψ hΨ
    simpa using hΨ
  | cons x ys ih =>
    intro P hnd hprog hN Ψ hΨ
    have hx : x.1 ∉ P.map Prod.fst := by
      intro h
      rw [List.map_append, List.map_cons] at hnd
      exact (List.nodup_append.mp hnd).2.2 _ h _ List.mem_cons_self rfl
    have hxp : x ∈ D.prog := hprog x List.mem_cons_self
    obtain ⟨hid, hloc⟩ := hN x List.mem_cons_self
    have hstep : slotOp x.1 (N x.1) (fun _ => ContinuousLinearMap.id ℂ H) Ψ ∈
        QRead.runSpanF (H := H) D Φ ξ₀ (P ++ [x]) := by
      by_cases hxΦ : x.1 ∈ Φ
      · exact QRead.fault_step_runF hxp hx hxΦ _ (hloc hxΦ) _ hΨ
      · rw [hid hxΦ]
        exact QRead.ideal_step_runF hxp hxΦ _ hΨ
    have h := ih (P ++ [x]) (by simpa using hnd) (fun z hz => hprog z (List.mem_cons_of_mem _ hz))
      (fun z hz => hN z (List.mem_cons_of_mem _ hz)) _ hstep
    rw [List.append_assoc, List.singleton_append] at h
    rw [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton]
    exact h

variable [CompleteSpace H]

namespace HamModel

variable {D : STower.Circuit Out} {r : ℕ} (M : HamModel D H r)

/-- **One time step keeps the fault runs from a clear register**: the evolution of the step `j`
with the coupling switched off outside `Ξ` maps the combinations of fault runs of the locations
before `j` from the register `φ`, on the fault path `Ξ`, to those of the locations before
`j + 1`. -/
theorem stepEvol_mem_runSpanF (Ξ : Finset (Option D.L)) (φ : (D.Q → F2) → ℂ) {j : ℕ}
    (hj : j < M.steps) {Ψ : StateSp (Cfg D.L D.Q) H}
    (hΨ : Ψ ∈ QRead.runSpanF D Ξ.eraseNone (QRead.cfgOf φ) (M.before j)) :
    M.stepEvol Ξ j Ψ ∈ QRead.runSpanF D Ξ.eraseNone (QRead.cfgOf φ) (M.before (j + 1)) := by
  obtain ⟨ι, _, E, N, hid, hloc, hEq⟩ := M.stepEvol_apply_clear Ξ hj
  have hclear : ∀ p : Cfg D.L D.Q, (∃ x ∈ M.layer j, p.1 x.1 = true) → Ψ p = 0 := by
    rintro p ⟨x, hx, hpx⟩
    refine apply_eq_zero_of_mem_runSpanF D φ hΨ (fun hmem => ?_) p hpx
    obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hmem
    have h1 := (List.mem_filter.mp hy).2
    have h2 := (M.mem_layer.mp hx).2
    rw [hyx, decide_eq_true_eq] at h1
    omega
  have hnd : ((M.before j ++ M.layer j).map Prod.fst).Nodup := by
    rw [← M.before_succ]
    exact D.nodup.sublist (List.filter_sublist.map _)
  rw [hEq Ψ hclear, M.before_succ]
  exact Submodule.sum_mem _ fun i _ => qbOp_one_mem_runSpanF D (E i)
    (prod_slotOp_mem_runSpanF D _ (N i) (M.layer j) (M.before j) hnd
      (fun x hx => (M.mem_layer.mp hx).1)
      (fun x hx => ⟨fun h => hid i x hx (mt Finset.mem_eraseNone.mpr h),
        fun _ b => hloc i x hx b⟩) Ψ hΨ)

/-- **The evolution with the coupling switched off outside `Ξ`** sends `vec 0 φ h₀` to a
combination of fault runs of the circuit on `Ξ` from the register `φ`, tensored with bath
vectors. -/
theorem switchedEvolution_mem_runSpanF (Ξ : Finset (Option D.L)) (φ : (D.Q → F2) → ℂ)
    (h₀ : H) :
    switchedEvolution M.HS M.HB M.hSB M.cloc M.steps Ξ (vec 0 φ h₀) ∈
      QRead.runSpanF D Ξ.eraseNone (QRead.cfgOf φ) D.prog := by
  rw [M.switchedEvolution_eq]
  have key : ∀ j ≤ M.steps, tprod (M.stepEvol Ξ) j (vec 0 φ h₀) ∈
      QRead.runSpanF (H := H) D Ξ.eraseNone (QRead.cfgOf φ) (M.before j) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [NonMarkovianModel.tprod_zero, one_apply_eq_self, M.before_zero, QRead.vec_eq_tensV]
      exact Submodule.subset_span ⟨_, ⟨idealM D, idealM_mem_frames D _, rfl⟩, h₀, rfl⟩
    | succ j ih =>
      intro hj
      exact M.stepEvol_mem_runSpanF Ξ φ hj (ih (Nat.le_of_succ_le hj))
  simpa only [M.before_steps] using key M.steps le_rfl

end HamModel

/-- **The fault-path operator of `Ω` from any register state**: from `vec 0 φ h₀` it gives a
combination of fault runs on `Ω` from the configuration with register `φ`, tensored with bath
vectors. -/
theorem HamModel.W_mem_runSpanF {D : STower.Circuit Out} {r : ℕ} (M : HamModel D H r)
    (Ω : Finset D.L) (φ : (D.Q → F2) → ℂ) (h₀ : H) :
    M.W Ω (vec 0 φ h₀) ∈ QRead.runSpanF D Ω (QRead.cfgOf φ) D.prog := by
  rw [W, limitW, _root_.sum_apply]
  refine Submodule.sum_mem _ fun Ξ hΞ => ?_
  have hsub : Ξ.eraseNone ⊆ Ω := fun l hl => by
    have := Finset.mem_powerset.mp hΞ (Finset.mem_eraseNone.mp hl)
    simpa using this
  rw [_root_.smul_apply]
  exact Submodule.smul_of_tower_mem _ _
    (runSpanF_mono D hsub _ _ (M.switchedEvolution_mem_runSpanF Ξ φ h₀))

end Model

section Factor

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MagicIn A Rm)
  (F : Fac)

/-- **The good fault paths of the level `n`**: no malignant set of the composite (a location other
than an input wait, or a malignant set of leaves of a factory) lies in the level-`0` bad set. -/
def goodW (n : ℕ) (Ω : Finset (lvn A M F n).B.L) : Prop :=
  ¬ ∃ S ∈ malSet A M F, S ⊆ jbadToW (compMagic A M F) n Ω

noncomputable instance (n : ℕ) : DecidablePred (goodW A M F n) := Classical.decPred _

/-- **A set of raw magic qubits without malignant set**: for every magic qubit `r` of the
consumer, the leaves of its factory in the set contain no malignant set of the factory. -/
def NoMal (S : Finset (Rm × F.Lv)) : Prop :=
  ∀ r, ∀ T ∈ F.mal, ¬ ∀ v ∈ T, (r, v) ∈ S

/-- The level-`0` bad set of a good fault path consists of leaves. -/
theorem jbadToW_subset_leafW {n : ℕ} {Ω : Finset (lvn A M F n).B.L}
    (hΩ : goodW A M F n Ω) : jbadToW (compMagic A M F) n Ω ⊆ leafW A M F := by
  intro l hl
  rcases l with x | l
  · exact mem_image_of_mem _ (mem_univ x)
  · exact absurd ⟨{Sum.inr l}, mem_union_left _ (mem_image_of_mem _ (mem_univ l)),
      singleton_subset_iff.mpr hl⟩ hΩ

/-- The bad leaves of a good fault path contain no malignant set of a factory. -/
theorem noMal_leafBad {n : ℕ} {Ω : Finset (lvn A M F n).B.L}
    (hΩ : goodW A M F n Ω) : NoMal F (leafBad A M F n Ω) := by
  classical
  intro r T hT hall
  refine hΩ ⟨_, mem_union_right _ (mem_biUnion.mpr ⟨r, mem_univ _, mem_image_of_mem _ hT⟩), ?_⟩
  intro y hy
  obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
  exact (mem_filter.mp (hall v hv)).2

/-- **The consumer's Kraus operator of the branch `mc` under the flags of `f`.** -/
noncomputable def consKf (f mc : A.C.L → Bool) : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ :=
  skprod A.C.basis (A.had f) (A.ph f) A.C.dg 0 A.C.prog mc

/-- **A branch of a slice of the composite**: with the flags of a record `κ` whose factory part
is the record of the branch `m`, the factories act on their own records, then the consumer acts
with the flags of the consumer's part of `κ`. -/
theorem comp_branch_slice (κ m : (Rm × F.L) ⊕ A.C.L → Bool)
    (hκ : ∀ rl, κ (.inl rl) = qrec (compC A M F).basis 0 (compProg A M F) m (.inl rl))
    (ψ : (A.C.Q ⊕ (Rm × F.Q) → F2) → ℂ) :
    skprod (compC A M F).basis (compHad A F κ) (compPh A F κ) (compC A M F).dg 0
        (compProg A M F) m *ᵥ ψ =
      liftM Sum.inl (consKf A (κ ∘ Sum.inr) (m ∘ Sum.inr)) *ᵥ
        facState A M F (fun rl => m (.inl rl)) ψ := by
  have hblk : ∀ k, skprod (compC A M F).basis (compHad A F κ) (compPh A F κ) (compC A M F).dg 0
      (facBlk A M F k) m = liftM (gr A M F ((eR (Rm := Rm)).symm k))
        (F.kraus fun l => m (.inl ((eR (Rm := Rm)).symm k, l))) := by
    intro k
    have e : facBlk A M F k = (F.prog.map fun x => (x.1, x.2.map (gr A M F
        ((eR (Rm := Rm)).symm k)) (gr_injective A M F _))).map
          fun x => ((Sum.inl ((eR (Rm := Rm)).symm k, x.1) : (Rm × F.L) ⊕ A.C.L), x.2) := by
      simp [facBlk, List.map_map, Function.comp_def]
    have e1 : (compPh A F κ ∘ fun l => (Sum.inl ((eR (Rm := Rm)).symm k, l) :
        (Rm × F.L) ⊕ A.C.L)) = F.ph (qrec (fun _ => false) 0 F.prog
          fun l => m (.inl ((eR (Rm := Rm)).symm k, l))) := by
      funext l
      simp only [Function.comp_apply, compPh, Sum.elim_inl]
      refine congrArg (F.ph · l) ?_
      funext l'
      rw [hκ, compRec_inl]
    rw [e, skprod_mapL (fun l => (Sum.inl ((eR (Rm := Rm)).symm k, l) : (Rm × F.L) ⊕ A.C.L)),
      e1, Fac.kraus, liftM_skprod (gr_injective A M F _)]
    rfl
  have hcons : skprod (compC A M F).basis (compHad A F κ) (compPh A F κ) (compC A M F).dg 0
      (consBlk (Rm := Rm) A F) m = liftM Sum.inl (consKf A (κ ∘ Sum.inr) (m ∘ Sum.inr)) := by
    have e : consBlk (Rm := Rm) A F = (A.C.prog.map fun x => (x.1, x.2.map Sum.inl
        Sum.inl_injective)).map fun x => ((Sum.inr x.1 : (Rm × F.L) ⊕ A.C.L), x.2) := by
      simp [consBlk, List.map_map, Function.comp_def]
    rw [e, skprod_mapL Sum.inr, consKf, liftM_skprod Sum.inl_injective]
    rfl
  rw [compProg, DistillCircuit.skprod_append_mulVec, skprod_flatMap_mulVec, hcons, facState]
  simp only [hblk]

-- SKEL unit=g15.dist_factor size=L route=branches of gE; comp_branch_slice; Fac.output per branch
/-- **Leaf faults do not change the consumer's law in a slice.** Let `X` and `Y` act on sets of
raw magic qubits without malignant set. On the logical records with the factory part of `κ'`,
the ideal level-`0` effect in the slice `κ'`, between `X |T⟩^{⊗}` and `Y |T⟩^{⊗}`, is the
consumer's law under the flags of `κ'` times a constant. -/
theorem leaf_factor (κ' : (compW A M F).C.L → Bool) {S₁ S₂ : Finset (Rm × F.Lv)}
    (hS₁ : NoMal F S₁) (hS₂ : NoMal F S₂) {X Y : Matrix (Rm × F.Lv → F2) (Rm × F.Lv → F2) ℂ}
    (hX : IsLocalMat S₁ X) (hY : IsLocalMat S₂ Y) :
    ∃ c : ℂ, ∀ κ, fac A M F κ = fac A M F κ' →
      star (X *ᵥ tT) ⬝ᵥ (gR A M F κ' κ *ᵥ (Y *ᵥ tT)) =
        c * (pA A M (cons A M F κ') (cons A M F κ) : ℂ) := by
  sorry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

-- SKEL unit=g15.dist_factor size=M route=W_mem_runSpanF; factor_of_gram_on; gram_leaf_jlevelW
/-- **The factorization of the good slices** (Lemma 15.7 with the factories). For a model with
feed-forward of the level `n` and a bath state `h₀`, consider the good part of every slice `κ'`,
started from perfect `|T⟩` states. On the logical records with the factory part of `κ'`, its
decoded law is the consumer's law under the flags of `κ'` times a weight. -/
theorem exists_qlaw_factor (n : ℕ) {k : ℕ} (Mh : FFHamModel (lvn A M F n) H k) (h₀ : H)
    (κ' : (compW A M F).C.L → Bool) :
    ∃ a : ℝ, ∀ κ, fac A M F κ = fac A M F κ' →
      qlaw Mh (goodW A M F n) (vec 0 (isoM (jlevelW (compMagic A M F) n).ι *ᵥ tT) h₀) κ' κ =
        pA A M (cons A M F κ') (cons A M F κ) * a := by
  sorry

end Factor

end QHam
