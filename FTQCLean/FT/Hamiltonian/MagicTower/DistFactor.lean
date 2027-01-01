/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Coherent.PrefixRuns
import FTQCLean.FT.Hamiltonian.MagicTower.DistGramLeaf
import FTQCLean.FT.Hamiltonian.MagicTower.DistReflag
import FTQCLean.FT.Hamiltonian.MagicTower.DistanceSupport
import FTQCLean.FT.Tower.Coherent.Distill

/-!
# The branches of the composite circuit in a slice

The good part of a slice of the scheduled tower of the composite circuit is a combination of
fault runs on good fault paths, tensored with bath vectors. Their decoded Gram forms are those of
the level `0`, with operators on the bad leaves (`QHam.SMagic.gram_coarse_rw`). This file
computes the ideal level-`0` effects of a slice branch by branch: the factories act on their own
records, then the consumer acts with the flags of the slice. If every factory outputs `|T⟩` (the
field `output` of a factory, Section 13.4), a branch of the consumer contributes its probability on
perfect magic states times a factor of the factories.

## Main definitions

* `QHam.NoMal F S`: the set `S` of raw magic qubits contains no malignant set of any factory.
* `QHam.lv0Kraus`: the Kraus operator of a branch of the level `0` in a slice.

## Main statements

* `QHam.factor_of_gram_on`: vectors whose Gram forms are proportional to one law on a set of
  outcomes span vectors whose outcome distributions are proportional to it there.
* `QHam.runSpanF_mono`: combinations of fault runs on a fault path are combinations of fault runs on
  a larger one.
* `QHam.dot_gR_eq_sum`, `QHam.comp_branch_slice`, `QHam.dot_liftM_inl`: the ideal effects of a
  slice, branch by branch.

The factorization of the good fault runs, `QHam.gram_pair_rw`, is in
`FTQCLean.FT.Hamiltonian.MagicTower.RwFactor`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Lemma 15.7 (p. 312); Sections 13.4-13.5 (distillation, malignant sets).
-/

open Matrix Finset

namespace QHam

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower GateTeleportation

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

variable {Out : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The span of the fault runs from an input grows with the fault path. -/
theorem runSpanF_mono (D : STower.Circuit Out) {Φ Φ' : Finset D.L} (h : Φ ⊆ Φ')
    (ξ₀ : Cfg D.L D.Q → ℂ) (P : List (D.L × CSSTower.Op D.Q)) :
    QRead.runSpanF (H := H) D Φ ξ₀ P ≤ QRead.runSpanF D Φ' ξ₀ P :=
  Submodule.span_mono fun _ ⟨ξ, ⟨N, hN, hξ⟩, h₀, hw⟩ =>
    ⟨ξ, ⟨N, frames_mono D h hN, hξ⟩, h₀, hw⟩

end Runs

section Leaf

variable {R : Type} [Fintype R] [DecidableEq R]

/-- The register `|T⟩^{⊗ R}` with one qubit set: `|T⟩` is a product state. -/
theorem tT_update (τ : R → F2) (x : R) (a : F2) :
    tT (Function.update τ x a) = magicStateT a * ∏ r ∈ univ.erase x, magicStateT (τ r) := by
  rw [tT, ← mul_prod_erase univ _ (mem_univ x), Function.update_self]
  congr 1
  exact prod_congr rfl fun r hr => by rw [Function.update_of_ne (ne_of_mem_erase hr)]

/-- **An operator local on `S` keeps `|T⟩` on the qubits outside `S`.** -/
theorem facT_mulVec_tT {S : Finset R} {X : Matrix (R → F2) (R → F2) ℂ} (hX : IsLocalMat S X)
    {x : R} (hx : x ∉ S) : FacT (X *ᵥ tT) x := by
  intro τ
  set e : R → F2 := Pi.single x 1 with he
  have hz : ∀ q ∈ S, e q = 0 := fun q hq =>
    Pi.single_eq_of_ne (fun h : q = x => hx (h ▸ hq)) _
  have h1 : Function.update τ x 1 = Function.update τ x 0 + e := by
    funext q
    by_cases hq : q = x
    · subst hq; simp [he]
    · simp [he, Function.update_of_ne hq, Pi.single_eq_of_ne hq]
  have hshift : ∀ y, X (Function.update τ x 0 + e) (y + e) = X (Function.update τ x 0) y :=
    fun y => hX.2 _ _ e hz
  rw [h1]
  simp only [mulVec, dotProduct, sum_mul]
  rw [← Equiv.sum_comp (Equiv.addRight e)
    (fun y => X (Function.update τ x 0 + e) y * tT y * magicStateT 0)]
  refine sum_congr rfl fun y _ => ?_
  simp only [Equiv.coe_addRight]
  rw [hshift]
  by_cases hy : y x = 0
  · have hyu : Function.update y x 0 = y := by rw [← hy, Function.update_eq_self]
    have hyu' : Function.update y x 1 = y + e := by
      funext q
      by_cases hq : q = x
      · subst hq; simp [he, hy]
      · simp [he, Function.update_of_ne hq, Pi.single_eq_of_ne hq]
    have ht := tT_update y x 1
    have ht0 := tT_update y x 0
    rw [hyu'] at ht
    rw [hyu] at ht0
    rw [mul_assoc, mul_assoc, ht, ht0]
    ring
  · rw [hX.1 _ y ⟨x, hx, by simpa using fun h => hy h.symm⟩]
    simp

end Leaf

section Iso

variable {R Q : Type} [Fintype R] [DecidableEq R] [Fintype Q] [DecidableEq Q] {ι : R → Q}

omit [Fintype R] [DecidableEq R] [Fintype Q] [DecidableEq Q] in
/-- A configuration is the extension of its register exactly when it vanishes off the
register qubits. -/
theorem eq_ext_comp_iff (hι : Function.Injective ι) (σ : Q → F2) :
    σ = ext ι (σ ∘ ι) ↔ ∀ q, q ∉ Set.range ι → σ q = 0 := by
  constructor
  · intro h q hq
    rw [h, ext_off _ hq]
  · intro h
    funext q
    by_cases hq : q ∈ Set.range ι
    · obtain ⟨r, rfl⟩ := hq
      exact (congrFun (ext_comp hι (σ ∘ ι)) r).symm
    · rw [ext_off _ hq, h q hq]

omit [DecidableEq Q] in
/-- **The placed register state**: `(isoM ι u)(σ) = u (σ ∘ ι)` if `σ` vanishes off the register
qubits, `0` otherwise. -/
theorem isoM_mulVec_apply (hι : Function.Injective ι) (u : (R → F2) → ℂ) (σ : Q → F2) :
    (isoM ι *ᵥ u) σ = if σ = ext ι (σ ∘ ι) then u (σ ∘ ι) else 0 := by
  simp only [mulVec, dotProduct, isoM, ite_mul, one_mul, zero_mul]
  split_ifs with h
  · rw [sum_eq_single (σ ∘ ι)]
    · rw [ite_eq_left h]
    · intro t _ ht
      exact ite_eq_right fun he => ht (by rw [he, ext_comp hι])
    · simp
  · exact sum_eq_zero fun t _ => ite_eq_right fun he => h (by rw [he, ext_comp hι])

/-- Placing a register state keeps `|T⟩` on a register qubit. -/
theorem facT_isoM (hι : Function.Injective ι) {u : (R → F2) → ℂ} {x : R} (hu : FacT u x) :
    FacT (isoM ι *ᵥ u) (ι x) := by
  intro τ
  have hc : ∀ a, Function.update τ (ι x) a ∘ ι = Function.update (τ ∘ ι) x a := fun a =>
    Function.update_comp_eq_of_injective _ hι _ _
  have hr : ∀ a, (Function.update τ (ι x) a = ext ι (Function.update τ (ι x) a ∘ ι)) ↔
      ∀ q, q ∉ Set.range ι → τ q = 0 := fun a => by
    rw [eq_ext_comp_iff hι]
    refine forall_congr' fun q => imp_congr_right fun hq => ?_
    rw [Function.update_of_ne fun h => hq ⟨x, h.symm⟩]
  rw [isoM_mulVec_apply hι, isoM_mulVec_apply hι]
  by_cases h : ∀ q, q ∉ Set.range ι → τ q = 0
  · rw [ite_eq_left ((hr 1).mpr h), ite_eq_left ((hr 0).mpr h), hc, hc]
    exact hu _
  · rw [ite_eq_right (mt (hr 1).mp h), ite_eq_right (mt (hr 0).mp h), zero_mul, zero_mul]

omit [DecidableEq Q] in
/-- A placed register state is `|0⟩` off the register qubits. -/
theorem zeroAt_isoM (hι : Function.Injective ι) (u : (R → F2) → ℂ) {q : Q}
    (hq : q ∉ Set.range ι) : ZeroAt (isoM ι *ᵥ u) q := fun σ hσ => by
  rw [isoM_mulVec_apply hι, ite_eq_right fun h => hσ ((eq_ext_comp_iff hι σ).mp h q hq)]

end Iso

section Factor

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MagicIn A Rm)
  (F : Fac)

/-- **A set of raw magic qubits without malignant set**: for every magic qubit `r` of the
consumer, the leaves of its factory in the set contain no malignant set of the factory. -/
def NoMal (S : Finset (Rm × F.Lv)) : Prop :=
  ∀ r, ∀ T ∈ F.mal, ¬ ∀ v ∈ T, (r, v) ∈ S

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

omit [DecidableEq Rm] in
/-- **The inner product of two branches of the consumer**: on factory outputs with `|T⟩` on the
magic qubits and `|0⟩` on the other qubits of the consumer, the consumer's operator `K` gives
the inner product of `K` on perfect magic states, times that of the factory parts. -/
theorem dot_liftM_inl {Z : Type} [Fintype Z] [DecidableEq Z]
    (K : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ) {w w' : (A.C.Q ⊕ Z → F2) → ℂ}
    (hT : ∀ r, FacT w (.inl (M.ι r))) (hz : ∀ q, (∀ r, M.ι r ≠ q) → ZeroAt w (.inl q))
    (hT' : ∀ r, FacT w' (.inl (M.ι r))) (hz' : ∀ q, (∀ r, M.ι r ≠ q) → ZeroAt w' (.inl q)) :
    star (liftM Sum.inl K *ᵥ w) ⬝ᵥ (liftM Sum.inl K *ᵥ w') =
      (star (K *ᵥ phiT M.ι) ⬝ᵥ (K *ᵥ phiT M.ι)) *
        ∑ y : Z → F2, star (w (Sum.elim 0 y) / ∏ _r : Rm, magicStateT 0) *
          (w' (Sum.elim 0 y) / ∏ _r : Rm, magicStateT 0) := by
  have hP : (∏ _r : Rm, magicStateT 0) ≠ 0 :=
    prod_ne_zero_iff.mpr fun _ _ => GateTeleportation.magicStateT_ne_zero 0
  have hv : ∀ {w : (A.C.Q ⊕ Z → F2) → ℂ}, (∀ r, FacT w (.inl (M.ι r))) →
      (∀ q, (∀ r, M.ι r ≠ q) → ZeroAt w (.inl q)) → ∀ τ, (liftM Sum.inl K *ᵥ w) τ =
        (K *ᵥ phiT M.ι) (τ ∘ Sum.inl) *
          (w (Sum.elim (0 : A.C.Q → F2) (τ ∘ Sum.inr)) / ∏ _r : Rm, magicStateT 0) := by
    intro w hT hz τ
    rw [liftM_mulVec Sum.inl_injective, mulVec, dotProduct, sum_mul]
    refine sum_congr rfl fun u _ => ?_
    have h1 := prod_form A M w hT hz (Function.extend Sum.inl u τ)
    rw [Function.extend_comp Sum.inl_injective, extend_inl_comp] at h1
    rw [eq_div_of_mul_eq hP h1]
    ring
  simp only [dotProduct, Pi.star_apply, hv hT hz, hv hT' hz']
  rw [MagicRealize.sum_sumArrow, sum_mul_sum]
  refine sum_congr rfl fun u _ => sum_congr rfl fun y _ => ?_
  simp only [star_mul']
  change star ((K *ᵥ phiT M.ι) u) * star (w (Sum.elim 0 y) / _) *
    ((K *ᵥ phiT M.ι) u * (w' (Sum.elim 0 y) / _)) = _
  ring

/-- **The ideal Gram matrix between two vectors**: `⟨u, E_r w⟩ = ∑_{m ↦ r} ⟨K_m u, K_m w⟩`. -/
theorem dot_gE_mulVec {Out' : Type} (C : STower.Circuit Out') (u w : (C.Q → F2) → ℂ)
    (r : C.L → Bool) :
    star u ⬝ᵥ (gE C r *ᵥ w) = ∑ m, if C.qrecord 0 m = r then
      star (C.krausOf 0 m *ᵥ u) ⬝ᵥ (C.krausOf 0 m *ᵥ w) else 0 := by
  unfold gE
  rw [Matrix.sum_mulVec, dotProduct_sum]
  refine sum_congr rfl fun m _ => ?_
  split_ifs
  · rw [← mulVec_mulVec, star_mulVec_dot]
  · simp

/-- The pulled-back effect `gR` is the effect of the slice between the placed raw states. -/
theorem dot_gR (κ' κ : (compW A M F).C.L → Bool) (u w : (Rm × F.Lv → F2) → ℂ) :
    star u ⬝ᵥ (gR A M F κ' κ *ᵥ w) = star (isoM (leafQ A M F) *ᵥ u) ⬝ᵥ
      (gE ((lv0 A M F).slice κ') κ *ᵥ (isoM (leafQ A M F) *ᵥ w)) := by
  rw [gR, SMagic.gR, ← mulVec_mulVec, ← mulVec_mulVec, Matrix.star_mulVec,
    ← Matrix.dotProduct_mulVec]
  rfl

/-- **The consumer's law as a sum over its branches** on perfect magic states. -/
theorem pA_eq_sum (f o : A.C.L → Bool) :
    (pA A M f o : ℂ) = ∑ mc, if qrec A.C.basis 0 A.C.prog mc = o then
      star (consKf A f mc *ᵥ phiT M.ι) ⬝ᵥ (consKf A f mc *ᵥ phiT M.ι) else 0 := by
  rw [pA, embed_sigmaT M.inj, ← dot_gE]
  exact dot_gE_mulVec (reflag A.C (A.had f) (A.ph f) A.C.readout) _ _ o

/-- Fault-free input waits act as the identity. -/
theorem wK_zero_mulVec {Q Lw : Type} [Fintype Q] [DecidableEq Q] :
    ∀ (P : List (Lw × Op Q)), (∀ x ∈ P, ∃ q, x.2 = .wait q) → ∀ v : (Q → F2) → ℂ,
      wK (0 : Lw → Fault) P *ᵥ v = v
  | [], _, v => by simp [wK, skprod]
  | (l, op) :: P, hP, v => by
    obtain ⟨q, hq⟩ := hP (l, op) List.mem_cons_self
    simp only at hq
    subst hq
    rw [wK_cons, DistillCircuit.pmat_fault_noPauli (f := (0 : Lw → Fault) l) _
      DistillCircuit.noPauli_zero, one_mulVec]
    exact wK_zero_mulVec P (fun x hx => hP x (List.mem_cons_of_mem _ hx)) v

/-- **The Kraus operator of the branch `m` of the level `0` in the slice `κ'`**: the input
waits, then the composite with the flags of `κ'`. -/
noncomputable def lv0Kraus (κ' : (compW A M F).C.L → Bool)
    (m : (Rm × F.Lv) ⊕ ((Rm × F.L) ⊕ A.C.L) → Bool) :
    Matrix (A.C.Q ⊕ (Rm × F.Q) → F2) (A.C.Q ⊕ (Rm × F.Q) → F2) ℂ :=
  skprod (wBasis A M F) (Sum.elim (fun _ => false) (compHad A F (κ' ∘ Sum.inr)))
    (Sum.elim (fun _ => false) (compPh A F (κ' ∘ Sum.inr)))
    (Sum.elim (fun _ => false) (compC A M F).dg) 0 (wProg A M F) m

/-- **The pulled-back effect as a sum over the branches of the level `0`**:
`⟨u, gR κ' κ w⟩ = ∑_{m ↦ κ} ⟨K_m u, K_m w⟩`, the raw states placed on the leaves. -/
theorem dot_gR_eq_sum (κ' : (compW A M F).C.L → Bool)
    (κ : (Rm × F.Lv) ⊕ (comp A M F).C.L → Bool) (u w : (Rm × F.Lv → F2) → ℂ) :
    star u ⬝ᵥ (gR A M F κ' κ *ᵥ w) = ∑ m : (Rm × F.Lv) ⊕ ((Rm × F.L) ⊕ A.C.L) → Bool,
      if qrec (wBasis A M F) 0 (wProg A M F) m = κ then
        star (lv0Kraus A M F κ' m *ᵥ (isoM (leafQ A M F) *ᵥ u)) ⬝ᵥ
          (lv0Kraus A M F κ' m *ᵥ (isoM (leafQ A M F) *ᵥ w)) else 0 := by
  have h := dot_gE_mulVec ((lv0 A M F).slice κ') (isoM (leafQ A M F) *ᵥ u)
    (isoM (leafQ A M F) *ᵥ w) κ
  refine (dot_gR A M F κ' κ u w).trans (h.trans ?_)
  refine sum_congr rfl fun m _ => ?_
  split_ifs with h1 h2 h2 <;> first | rfl | exact absurd h1 h2 | exact absurd h2 h1

/-- **A branch of the level `0` of a slice**: the input waits act as the identity on the
outcome `0` and as `0` otherwise, then the composite acts with the flags of the slice. -/
theorem lv0Kraus_elim_mulVec (κ' : (compW A M F).C.L → Bool) (mw : Rm × F.Lv → Bool)
    (m : (Rm × F.L) ⊕ A.C.L → Bool) (v : (A.C.Q ⊕ (Rm × F.Q) → F2) → ℂ) :
    lv0Kraus A M F κ' (Sum.elim mw m) *ᵥ v = if mw = 0 then
      skprod (compC A M F).basis (compHad A F (κ' ∘ Sum.inr)) (compPh A F (κ' ∘ Sum.inr))
        (compC A M F).dg 0 (compProg A M F) m *ᵥ v else 0 := by
  rw [lv0Kraus, wProg, DistillCircuit.skprod_append_mulVec, skprod_mapL Sum.inl,
    skprod_mapL Sum.inr]
  split_ifs with h
  · subst h
    exact congrArg _ (wK_zero_mulVec _ (fun x hx => by
      obtain ⟨r, -, rfl⟩ := List.mem_map.mp hx
      exact ⟨_, rfl⟩) v)
  · obtain ⟨y, hy⟩ : ∃ y, mw y = true := by
      by_contra hc
      push Not at hc
      exact h (funext fun y => (by simpa using hc y : mw y = false))
    simp only [Function.comp_def, wBasis, Sum.elim_inl, Sum.elim_inr]
    rw [DistillCircuit.skprod_eq_zero_of_mem _ _ _ _ _ (P := waitList A M F)
      (x := (y, .wait (leafQ A M F y)))
      (List.mem_map.mpr ⟨y, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩) _
      (by simp [hy, skraus, hkraus, baseH, baseKraus]), zero_mulVec, mulVec_zero]

/-- **The factory part of the record of a branch of the factories**: nothing at the input
waits, the record of the branch of each factory at its locations. -/
def facRec (mf : Rm × F.L → Bool) : (Rm × F.Lv) ⊕ (Rm × F.L) → Bool :=
  Sum.elim (fun _ => false) fun rl => qrec (fun _ => false) 0 F.prog (fun l => mf (rl.1, l)) rl.2

/-- **The record of a branch of the level `0` of the composite**: nothing at the input waits,
the records of the factories on their branches, and the consumer's record. -/
theorem qrec_lv0_elim (mw : Rm × F.Lv → Bool) (mf : Rm × F.L → Bool) (mc : A.C.L → Bool) :
    qrec (wBasis A M F) 0 (wProg A M F) (Sum.elim mw (Sum.elim mf mc)) =
      Sum.elim (fun _ => false) (Sum.elim (fun rl => facRec F mf (.inr rl))
        (qrec A.C.basis 0 A.C.prog mc)) := by
  funext l
  rcases l with y | rl | j
  · rw [qrec_zero (wBasis A M F) (wProg A M F) (compW A M F).C.nodup, ite_eq_right]
    · rfl
    intro h
    obtain ⟨x, hx, hxl⟩ := List.any_eq_true.mp h
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
      obtain ⟨r, -, rfl⟩ := List.mem_map.mp hz
      simp [isMeas] at hxl
    · obtain ⟨z, -, rfl⟩ := List.mem_map.mp hx
      simp at hxl
  · exact (wRec_inr A M F 0 (fun _ => rfl) _ _).trans (compRec_inl A M F _ rl.1 rl.2)
  · exact (wRec_inr A M F 0 (fun _ => rfl) _ _).trans (compRec_inr A M F _ j)

end Factor

end QHam
