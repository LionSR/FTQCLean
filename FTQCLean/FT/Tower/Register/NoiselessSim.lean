/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Register.NoiselessLogical

/-!
# Noiseless simulation of a register

This file proves the noiseless half of the lane hypotheses of fault tolerance
(`RGadgets.IsLaneFT.law`) for logical register gadgets (`RGadgets.IsLogical`), for any number of
logical qubits `μ` per block: the noiseless decoded record law of a block is the product of the
logical record laws of its `μ` logical qubits (`RGadgets.IsLogical.law`).

The proof is the one-qubit proof (`Gadgets.SimRel.sum_decode_recLaw` and
`Gadgets.IsLogical.simRel`) with the simulated state on the logical systems `μ → F2` of the
blocks:

* the decoder of a lane runs along the locations, reading the record of one rectangle at a time
  and returning the outcomes of all logical qubits of a location (`RGadgets.decodeLane_eq_run`);
  the noiseless simulation along a list of steps (`Noiseless.sum_runOut`) is `Noiseless.sum_run`
  with outcomes in any type;
* the invariant of the simulation (`RGadgets.IsLogical.Inv`) is preserved by the rectangles
  (`RGadgets.IsLogical.rect_step`), so the encoded records decoded to `r₀` have total squared
  norm the squared norm of the simulated branch `r₀`, every location acting on every logical
  qubit of its blocks (`RGadgets.IsLogical.sum_rdecode_recLaw`);
* the simulated branch is a product over the logical qubits: an operation acting on every
  logical qubit maps a product of vectors of the copies to the product of the images
  (`Op.laneMat_mulVec_prodVec`), so its squared norm is the product of the record laws of the
  copies (`Frag.vecNormSq_listOp_laneMat`).

The records of nonzero law of the encoded circuit are ideal when the junk states of the fragments
are supported on ideal records (`RGadgets.IsLogical.SupportedIn.recordsIdeal`), the register form
of `Gadgets.IsLogical.SupportedIn.recordsIdeal`; this is the field `support` of
`RGadgets.RCertificateT`.

Source: Yamasaki–Koashi, arXiv:2207.08826v3, the encoded gadgets of `Q_{r_l}` simulate the
logical circuit on all `K_{r_l}` logical qubits of a block (eq. `k_Q_l` and the gadget section);
Aliferis–Gottesman–Preskill, quant-ph/0504218, §3 (correctness of rectangles); Gottesman,
*Surviving as a Quantum Computer in a Classical World*, Sections 10.1.3 and 14.3.

## Main definitions

* `FTQCLean.Tower.RGadgets.rdecode`: the decoder of a lane as a run along the locations.
* `FTQCLean.Tower.RGadgets.IsLogical.Inv`: the invariant of the simulation.
* `FTQCLean.Tower.RGadgets.IsLogical.SupportedIn`: junk states supported on ideal records.

## Main statements

* `FTQCLean.Tower.RGadgets.IsLogical.law`: noiseless simulation of a register.
* `FTQCLean.Tower.RGadgets.IsLogical.SupportedIn.recordsIdeal`: the fault-free records are ideal.
-/

open Finset Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace FTQCLean.Tower

open Noiseless

/-! ### Noiseless simulation step by step, with outcomes in any type -/

namespace Noiseless

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)] {Fr Ω : Type} [DecidableEq Ω]

/-- One step of the decoder with outcomes in `Ω`: the state and the decoded record after step
`i`. -/
def runStepOut (step : ∀ i, Fr → X i → Fr × Ω) (s : ∀ i, X i) (st : Fr × (ι → Ω)) (i : ι) :
    Fr × (ι → Ω) :=
  ((step i st.1 (s i)).1, Function.update st.2 i (step i st.1 (s i)).2)

/-- The decoder with outcomes in `Ω` run along a list of steps. -/
def runOut (step : ∀ i, Fr → X i → Fr × Ω) (s : ∀ i, X i) (ℓ : List ι) (st : Fr × (ι → Ω)) :
    Fr × (ι → Ω) :=
  ℓ.foldl (runStepOut step s) st

/-- **Noiseless simulation along a list of steps**, with outcomes in any type `Ω` (the form of
`Noiseless.sum_run` with the decoded outcome of a step in `Ω`; Aliferis–Gottesman–Preskill,
quant-ph/0504218, §3). -/
theorem sum_runOut {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (step : ∀ i, Fr → X i → Fr × Ω) (A : ∀ _ : ι, Ω → Matrix n n ℂ)
    (K : ∀ i, X i → Matrix m m ℂ) (wt : ∀ i, Fr → X i → ℝ)
    (Rel : List ι → Fr → ℝ → (m → ℂ) → (n → ℂ) → Prop)
    (hstep : ∀ i ℓ f c Φ ψ x, Rel (i :: ℓ) f c Φ ψ →
      Rel ℓ (step i f x).1 (c * wt i f x) (K i x *ᵥ Φ) (A i (step i f x).2 *ᵥ ψ))
    (hend : ∀ f c Φ ψ, Rel [] f c Φ ψ → vecNormSq Φ = c * vecNormSq ψ)
    (hwt : ∀ i f b, A i b ≠ 0 → ∑ x with (step i f x).2 = b, wt i f x = 1)
    (ℓ : List ι) (hℓ : ℓ.Nodup) (f : Fr) (c : ℝ) (Φ : m → ℂ) (ψ : n → ℂ) (h : Rel ℓ f c Φ ψ)
    (r r₀ : ι → Ω) (s₀ : ∀ i, X i) :
    ∑ s ∈ agreeOff ℓ s₀, (if (runOut step s ℓ (f, r)).2 = r₀ then
        vecNormSq (listOp (fun i => K i (s i)) ℓ *ᵥ Φ) else 0) =
      if ∀ i, i ∉ ℓ → r i = r₀ i then c * vecNormSq (listOp (fun i => A i (r₀ i)) ℓ *ᵥ ψ) else 0 :=
          by
  induction ℓ generalizing f c Φ ψ r s₀ with
  | nil =>
    have hset : agreeOff [] s₀ = {s₀} := by
      ext s
      simp only [agreeOff, List.not_mem_nil, not_false_eq_true, forall_const, mem_filter,
        mem_univ, true_and, mem_singleton]
      exact ⟨fun h => funext h, fun h i => h ▸ rfl⟩
    rw [hset, sum_singleton]
    simp only [runOut, List.foldl_nil, listOp_nil, one_mulVec, List.not_mem_nil,
      not_false_eq_true, forall_const]
    by_cases hr : r = r₀
    · rw [ite_eq_left hr, ite_eq_left fun i => congrFun hr i]
      simpa using hend f c Φ ψ h
    · rw [ite_eq_right hr, ite_eq_right fun h' => hr (funext h')]
  | cons i ℓ ih =>
    have hi : i ∉ ℓ := (List.nodup_cons.1 hℓ).1
    rw [← sum_fiberwise (agreeOff (i :: ℓ) s₀) (fun s => s i)]
    simp_rw [agreeOff_filter hi]
    have key : ∀ x : X i, ∑ s ∈ agreeOff ℓ (Function.update s₀ i x),
        (if (runOut step s (i :: ℓ) (f, r)).2 = r₀ then
          vecNormSq (listOp (fun i => K i (s i)) (i :: ℓ) *ᵥ Φ) else 0) =
        if (step i f x).2 = r₀ i ∧ ∀ j, j ∉ i :: ℓ → r j = r₀ j then
          c * wt i f x * vecNormSq (listOp (fun i => A i (r₀ i)) ℓ *ᵥ (A i (r₀ i) *ᵥ ψ)) else 0 :=
              by
      intro x
      have hs : ∀ s ∈ agreeOff ℓ (Function.update s₀ i x), s i = x := fun s hs => by
        rw [(mem_filter.1 hs).2 i hi, Function.update_self]
      refine (sum_congr rfl fun s hsm => ?_).trans
        ((ih (List.nodup_cons.1 hℓ).2 _ _ _ _ (hstep i ℓ f c Φ ψ x h)
          (Function.update r i (step i f x).2) (Function.update s₀ i x)).trans ?_)
      · have hsi := hs s hsm
        simp only [runOut, List.foldl_cons, runStepOut, listOp_cons, ← mulVec_mulVec, hsi]
        rfl
      · have hcond : (∀ j, j ∉ ℓ → Function.update r i (step i f x).2 j = r₀ j) ↔
            ((step i f x).2 = r₀ i ∧ ∀ j, j ∉ i :: ℓ → r j = r₀ j) := by
          constructor
          · intro h'
            refine ⟨by simpa using h' i hi, fun j hj => ?_⟩
            rw [List.mem_cons, not_or] at hj
            have := h' j hj.2
            rwa [Function.update_of_ne hj.1] at this
          · rintro ⟨h1, h2⟩ j hj
            by_cases hji : j = i
            · subst hji
              simpa using h1
            · rw [Function.update_of_ne hji]
              exact h2 j (by simp [hji, hj])
        rw [if_congr hcond rfl rfl]
        by_cases hc : (step i f x).2 = r₀ i ∧ ∀ j, j ∉ i :: ℓ → r j = r₀ j
        · rw [ite_eq_left hc, ite_eq_left hc, hc.1]
        · rw [ite_eq_right hc, ite_eq_right hc]
    rw [sum_congr rfl fun x _ => key x, listOp_cons, ← mulVec_mulVec]
    by_cases hag : ∀ j, j ∉ i :: ℓ → r j = r₀ j
    · rw [ite_eq_left hag]
      rw [sum_congr rfl fun x _ => if_congr (and_iff_left hag) rfl rfl, ← sum_filter]
      by_cases hA : A i (r₀ i) = 0
      · simp [hA, vecNormSq_zero]
      · rw [← sum_mul, ← mul_sum, hwt i f (r₀ i) hA, mul_one]
    · rw [ite_eq_right hag]
      exact sum_eq_zero fun x _ => ite_eq_right fun hc => hag hc.2

end Noiseless

/-! ### Products over the logical qubits -/

variable {μ : Type} [Fintype μ] [DecidableEq μ]

namespace Op

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The product over the logical qubits `a ∈ μ` of vectors of the copies `a`, as a vector on the
logical systems `μ → F2` of the blocks. -/
def prodVec (ψ : μ → (Q → F2) → ℂ) : (Q → μ → F2) → ℂ := fun σ => ∏ a, ψ a fun q => σ q a

/-- The entries of an operation on every logical qubit are the products of the entries of the
operation on the copies. -/
theorem laneMat_apply (o : Op Q) (b : μ → F2) (σ τ : Q → μ → F2) :
    o.laneMat b σ τ = ∏ a, o.locMat (b a) (fun q => σ q a) (fun q => τ q a) := by
  simp only [laneMat, Op.locMat_eq_placeAlong o, ManyBody.placeAlong_apply, Kind.laneMat]
  by_cases h : ∀ v, (∀ u, o.qubit u ≠ v) → σ v = τ v
  · rw [ite_eq_left h]
    refine prod_congr rfl fun a _ => ?_
    rw [ite_eq_left fun v hv => congrFun (h v hv) a]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨v, hv, hne⟩ := h
    obtain ⟨a, ha⟩ : ∃ a, σ v a ≠ τ v a := by
      by_contra hc
      push Not at hc
      exact hne (funext hc)
    exact (prod_eq_zero (mem_univ a) (ite_eq_right fun h' => ha (h' v hv))).symm

/-- **An operation on every logical qubit acts on products of vectors copy by copy.** -/
theorem laneMat_mulVec_prodVec (o : Op Q) (b : μ → F2) (ψ : μ → (Q → F2) → ℂ) :
    o.laneMat b *ᵥ prodVec ψ = prodVec fun a => o.locMat (b a) *ᵥ ψ a := by
  funext σ
  simp only [mulVec, dotProduct, prodVec, laneMat_apply, ← prod_mul_distrib]
  rw [Fintype.prod_sum]
  exact (Fintype.sum_equiv (Equiv.piComm fun (_ : Q) (_ : μ) => F2) _ _ fun τ => rfl)

/-- The initial vector of the logical systems is the product of the initial vectors of the
copies. -/
theorem regVac_eq_prodVec :
    regVac (μ → F2) Q = prodVec fun _ : μ => (Pi.single 0 1 : (Q → F2) → ℂ) := by
  funext σ
  simp only [regVac, prodVec, Pi.single_apply]
  by_cases hσ : σ = 0
  · subst hσ
    simp only [↓reduceIte]
    exact (prod_eq_one fun a _ => ite_eq_left rfl).symm
  · rw [ite_eq_right hσ]
    obtain ⟨q, a, h⟩ : ∃ q a, σ q a ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hσ (funext fun q => funext (hc q))
    exact (prod_eq_zero (mem_univ a) (ite_eq_right fun h' => h (congrFun h' q))).symm

/-- The squared norm of a product of vectors is the product of the squared norms. -/
theorem vecNormSq_prodVec (ψ : μ → (Q → F2) → ℂ) : vecNormSq (prodVec ψ) = ∏ a,
    vecNormSq (ψ a) := by
  simp only [vecNormSq, prodVec, map_prod]
  rw [Fintype.prod_sum]
  exact (Fintype.sum_equiv (Equiv.piComm fun (_ : Q) (_ : μ) => F2) _ _ fun τ => rfl)

end Op

namespace Frag

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The product of the operations of a list of locations on every logical qubit acts on products
of vectors copy by copy. -/
theorem listOp_laneMat_mulVec_prodVec (P : Frag Q) (s : μ → P.Loc → F2) :
    ∀ (ℓ : List P.Loc) (ψ : μ → (Q → F2) → ℂ),
      Noiseless.listOp (fun L => (P.op L).laneMat fun a => s a L) ℓ *ᵥ Op.prodVec ψ =
        Op.prodVec fun a => Noiseless.listOp (fun L => (P.op L).locMat (s a L)) ℓ *ᵥ ψ a
  | [], ψ => by simp only [Noiseless.listOp_nil, one_mulVec]
  | L :: ℓ, ψ => by
    simp only [Noiseless.listOp_cons, ← mulVec_mulVec, Op.laneMat_mulVec_prodVec]
    exact listOp_laneMat_mulVec_prodVec P s ℓ _

/-- **The simulated branch of a register factors over the logical qubits**: the squared norm of
the branch with outcomes `s a L` of the fragment acting on every logical qubit is the product
over `a` of the ideal record laws of `s a`. -/
theorem vecNormSq_listOp_laneMat (P : Frag Q) (s : μ → P.Loc → F2) :
    vecNormSq (Noiseless.listOp (fun L => (P.op L).laneMat fun a => s a L) P.order *ᵥ regVac (μ
        → F2) Q) =
      ∏ a, P.recLaw (s a) := by
  rw [Op.regVac_eq_prodVec, listOp_laneMat_mulVec_prodVec, Op.vecNormSq_prodVec]
  exact prod_congr rfl fun a _ => (P.recLaw_eq_vecNormSq (s a)).symm

end Frag

/-! ### The decoder of a lane -/

namespace RGadgets

variable (G : RGadgets μ) {Out : Type} (C : Circ Out)

/-- **The decoder of a lane, run along the locations of `C`**: the decoded outcomes of all the
logical qubits of every location. -/
noncomputable def rdecode (s : G.toGadgets.EncLoc C → F2) : C.Loc → μ → F2 :=
  (runOut (G.rframeStep C) (G.toGadgets.rectRec C s) C.frag.order (fun _ => 0, fun _ => 0)).2

/-- **The decoder of a lane runs along the locations**, one rectangle at a time. -/
theorem decodeLane_eq_rdecode {κ Out' : Type} (C' : RCirc (μ × κ) Out')
    (s : G.toGadgets.EncLoc C'.base → F2) :
    G.decodeLane C' s = fun a L => G.rdecode C'.base s L a :=
  rfl

variable {G C}

namespace IsLogical

variable (H : G.IsLogical)

/-- **The weights of the records of a rectangle decoded to outcomes sum to `1`** (the register
form of `Gadgets.IsLogical.sum_wt`). -/
theorem sum_wt (L : C.Loc) (f : C.Q → Symp G.toGadgets.B F2) (b : μ → F2)
    (hb : (C.frag.op L).laneMat b ≠ 0) :
    ∑ x with (G.rframeStep C L f x).2 = b, H.wt L f x = 1 := by
  have hsplit : ∀ P : (G.toGadgets.RectLoc (C.frag.op L).kind → F2) → Prop, ∀ [DecidablePred P],
      ∀ F : _ → ℝ, ∑ x with P x, F x = ∑ g : (G.toGadgets.gate (C.frag.op L).kind).Loc → F2,
        ∑ u : Fin (C.frag.op L).kind.outArity × G.toGadgets.ec.Loc → F2,
          if P (Sum.elim g u) then F (Sum.elim g u) else 0 := by
    intro P _ F
    rw [sum_filter, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow _ _ _) _ _ fun x => ?_
    change _ = ite (P (Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr)))
      (F (Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr))) 0
    rw [Sum.elim_comp_inl_inr]
  by_cases hm : (C.frag.op L).kind.IsMeas
  · have hE : ∀ j : Fin (C.frag.op L).kind.outArity, False := fun j => by
      have := j.isLt
      have h0 := Kind.outArity_of_isMeas hm
      omega
    have : IsEmpty (Fin (C.frag.op L).kind.outArity × G.toGadgets.ec.Loc) := ⟨fun p => hE p.1⟩
    have hw : ∀ x, H.wt L f x = H.gateWt L f x := fun x => by
      rw [wt, prod_eq_one (fun j _ => (hE j).elim), mul_one]
    simp only [hw, gateWt, rframeStep, hm, ↓reduceIte]
    rw [hsplit]
    simp only [Sum.elim_inl, Fintype.sum_unique]
    exact (Finset.sum_filter _ _).symm.trans (H.sum_measJunk _ hm _ b)
  · have hb0 : b = 0 := by
      by_contra hb0
      refine hb ?_
      rw [Op.laneMat, Kind.laneMat_eq_zero hm hb0, ManyBody.placeAlong_zero]
    subst hb0
    rw [hsplit]
    simp only [rframeStep, hm, ↓reduceIte, wt, gateWt, Sum.elim_inl, Sum.elim_inr,
      ← mul_sum, sum_prod_curry_eq_one _ fun j => H.sum_ecJunk _, mul_one]
    exact H.sum_gateJunk _ hm _

/-- **The invariant of the simulation of a register** for the list `ℓ` of the locations still to
come (the register form of `Gadgets.IsLogical.Inv`): `ℓ` has no repetitions and its locations
may follow each other on every qubit, and the encoded vector is an encoded state of the simulated
vector whose discarded blocks are blocks of qubits no location of `ℓ` acts on (with encoders
vanishing off `|0…0⟩`), whose discarded ancillas are ancillas of locations not in `ℓ`, whose
encoder of a qubit is `|0…0⟩⟨0|` before a preparation and the encoder with the tracked frame
otherwise, whose encoders have projections fixing the simulated vector, and whose tracked frame
of a qubit before a preparation is `0`. -/
def Inv (ℓ : List C.Loc) (f : C.Q → Symp G.toGadgets.B F2) (c : ℝ)
    (Φ : (G.toGadgets.EncQ C → F2) → ℂ) (ψ : (C.Q → μ → F2) → ℂ) : Prop :=
  ℓ.Nodup ∧
  (∀ q, ℓ.Pairwise fun l l' => q ∈ (C.frag.op l).support → q ∈ (C.frag.op l').support →
      Kind.MayPrecede (C.frag.op l).kind (C.frag.op l').kind) ∧
  ∃ (D : Finset (G.toGadgets.EncQ C)) (ω : C.Q → Matrix (G.toGadgets.B → F2) (μ → F2) ℂ),
    RegEncState D ω c Φ ψ ∧
    (∀ q b, (.inl (q, b) : G.toGadgets.EncQ C) ∈ D →
      (∀ L ∈ ℓ, q ∉ (C.frag.op L).support) ∧ ∀ z w, ω q z w ≠ 0 → z = 0) ∧
    (∀ L a, (.inr (L, a) : G.toGadgets.EncQ C) ∈ D → L ∉ ℓ) ∧
    (∀ q L, ℓ.find? (fun L => q ∈ (C.frag.op L).support) = some L →
      ω q = if (C.frag.op L).kind.IsPrep then regFreshEnc G.toGadgets.B (μ → F2)
        else H.enc (f q)) ∧
    (∀ q, ManyBody.placeAt (X := fun _ : C.Q => μ → F2) q ((ω q)ᴴ * ω q) *ᵥ ψ = ψ) ∧
    ∀ q L, ℓ.find? (fun L => q ∈ (C.frag.op L).support) = some L → (C.frag.op L).kind.IsPrep →
      f q = 0

/-- The invariant holds initially for a well-formed circuit. -/
theorem inv_init (hC : C.frag.WellFormed) :
    H.Inv C.frag.order (fun _ => 0) 1 (Gadgets.vac (G.toGadgets.EncQ C))
      (regVac (μ → F2) C.Q) := by
  have hwf := (Frag.wellFormed_iff _).1 hC
  refine ⟨C.frag.nodup, fun q => (hwf q).2, ∅, fun _ => regFreshEnc G.toGadgets.B (μ → F2), ?_,
    fun q b h => by simp at h, fun L a h => by simp at h, fun q L hL => ?_, fun q => ?_,
    fun _ _ _ _ => rfl⟩
  · rw [← regEnc_regFreshEnc_mulVec_vac (Q := C.Q) (B := G.toGadgets.B) (Λ := μ → F2)
      (Anc := C.Loc × (G.toGadgets.GAnc ⊕ Fin 2 × G.toGadgets.EAnc))]
    exact RegEncState.init _ _
  · rw [ite_eq_left ((hwf q).1 L hL)]
  · rw [conjTranspose_regFreshEnc_mul, placeAt_regFreshProj_mulVec_vac]

/-- **The invariant is preserved by the rectangle of the next location** (the register form of
`Gadgets.IsLogical.inv_step`). -/
theorem inv_step (L : C.Loc) (ℓ : List C.Loc) (f : C.Q → Symp G.toGadgets.B F2) (c : ℝ)
    (Φ : (G.toGadgets.EncQ C → F2) → ℂ) (ψ : (C.Q → μ → F2) → ℂ)
    (x : G.toGadgets.RectLoc (C.frag.op L).kind → F2) (h : H.Inv (L :: ℓ) f c Φ ψ) :
    H.Inv ℓ (G.rframeStep C L f x).1 (c * H.wt L f x) (G.toGadgets.rectOp C L x *ᵥ Φ)
      ((C.frag.op L).laneMat (G.rframeStep C L f x).2 *ᵥ ψ) := by
  obtain ⟨hnd, hpw, D, ω, hE, hI1, hI2, hI3, hI4, hI5⟩ := h
  have hLsupp : ∀ j, (C.frag.op L).qubit j ∈ (C.frag.op L).support :=
    fun j => mem_map_of_mem _ (mem_univ j)
  have hin : ∀ j, ω ((C.frag.op L).qubit j) = if (C.frag.op L).kind.IsPrep then
      regFreshEnc G.toGadgets.B (μ → F2) else H.enc (f ((C.frag.op L).qubit j)) :=
    fun j => hI3 _ L (List.find?_cons_of_pos (by simpa using hLsupp j))
  have hD : ∀ s, G.toGadgets.embGate C L s ∉ D := by
    rintro (⟨j, b⟩ | a) hs
    · exact (hI1 _ b hs).1 L List.mem_cons_self (hLsupp j)
    · exact hI2 L (.inl a) hs List.mem_cons_self
  have hDec : ∀ j s, G.toGadgets.embEC C L j s ∉ D := by
    rintro j (b | e) hs
    · exact (hI1 _ b hs).1 L List.mem_cons_self (hLsupp _)
    · exact hI2 L _ hs List.mem_cons_self
  have hfresh : (C.frag.op L).kind.IsPrep → ∀ j,
      ManyBody.placeAt (X := fun _ : C.Q => μ → F2) ((C.frag.op L).qubit j)
        (regFreshProj (μ → F2)) *ᵥ ψ = ψ := by
    intro hp j
    have := hI4 ((C.frag.op L).qubit j)
    rwa [hin j, ite_eq_left hp, conjTranspose_regFreshEnc_mul] at this
  have hzero : (C.frag.op L).kind.IsPrep → ∀ j, f ((C.frag.op L).qubit j) = 0 :=
    fun hp j => hI5 _ L (List.find?_cons_of_pos (by simpa using hLsupp j)) hp
  obtain ⟨D', ω', hE', hsub, hnew, hval, hoff⟩ := H.rect_step L f x hE hin hD hDec hfresh hzero
  have hmeasLast : (C.frag.op L).kind.IsMeas → ∀ j, ∀ L' ∈ ℓ,
      (C.frag.op L).qubit j ∉ (C.frag.op L').support := fun hm j L' hL' hq =>
    ((List.pairwise_cons.1 (hpw _)).1 L' hL' (hLsupp j) hq).2 hm
  have hnotL : ∀ q, q ∉ (C.frag.op L).support → ¬∃ j, (C.frag.op L).qubit j = q :=
    fun q hq ⟨j, hj⟩ => hq (hj ▸ hLsupp j)
  have hfst : ∀ q, (¬∃ j, (C.frag.op L).qubit j = q) → (G.rframeStep C L f x).1 q = f q :=
    fun q hq => Gadgets.frameStep_fst_of_not _ _ _ _ hq
  refine ⟨(List.nodup_cons.1 hnd).2, fun q => (List.pairwise_cons.1 (hpw q)).2, D', ω', hE',
    ?_, ?_, ?_, ?_, ?_⟩
  · intro q b hqb
    by_cases hold : (.inl (q, b) : G.toGadgets.EncQ C) ∈ D
    · obtain ⟨h1, h2⟩ := hI1 q b hold
      refine ⟨fun L' hL' => h1 L' (List.mem_cons_of_mem _ hL'), ?_⟩
      rw [hoff q (hnotL q (h1 L List.mem_cons_self))]
      exact h2
    · rcases hnew _ hqb hold with ⟨a, ha⟩ | ⟨hm, j, b', hj⟩
      · exact absurd ha Sum.inl_ne_inr
      · simp only [Sum.inl.injEq, Prod.mk.injEq] at hj
        obtain ⟨rfl, rfl⟩ := hj
        refine ⟨hmeasLast hm j, ?_⟩
        rw [hval j, ite_eq_left hm]
        exact H.measEnc_zero _ _
  · intro L' a ha hL'
    by_cases hold : (.inr (L', a) : G.toGadgets.EncQ C) ∈ D
    · exact hI2 L' a hold (List.mem_cons_of_mem _ hL')
    · rcases hnew _ ha hold with ⟨a', ha'⟩ | ⟨-, j, b', hj⟩
      · simp only [Sum.inr.injEq, Prod.mk.injEq] at ha'
        exact (List.nodup_cons.1 hnd).1 (ha'.1 ▸ hL')
      · exact Sum.inr_ne_inl hj
  · intro q L' hL'
    have hL'mem := List.mem_of_find?_eq_some hL'
    have hqL' : q ∈ (C.frag.op L').support := by simpa using List.find?_some hL'
    by_cases hq : ∃ j, (C.frag.op L).qubit j = q
    · obtain ⟨j, rfl⟩ := hq
      obtain ⟨hp, hm⟩ := (List.pairwise_cons.1 (hpw _)).1 L' hL'mem (hLsupp j) hqL'
      rw [hval j, ite_eq_right hm, ite_eq_right hp]
    · have hqL : q ∉ (C.frag.op L).support := fun hs => hq (by simpa [Op.support] using hs)
      rw [hoff q hq, hfst q hq]
      exact hI3 q L' (by rw [List.find?_cons_of_neg (by simpa using hqL)]; exact hL')
  · intro q
    by_cases hq : ∃ j, (C.frag.op L).qubit j = q
    · obtain ⟨j, rfl⟩ := hq
      rw [hval j]
      by_cases hm : (C.frag.op L).kind.IsMeas
      · rw [ite_eq_left hm, mulVec_mulVec, Op.laneMat, ← Op.placeAlong_placeAt_basis,
          ← ManyBody.placeAlong_mul, H.measEnc_proj _ hm]
      · rw [ite_eq_right hm, H.enc_isometry, ManyBody.placeAt_one, one_mulVec]
    · have hc : Commute (ManyBody.placeAt (X := fun _ : C.Q => μ → F2) q ((ω q)ᴴ * ω q))
          ((C.frag.op L).laneMat (G.rframeStep C L f x).2) := by
        rw [Op.laneMat, ManyBody.placeAt]
        refine ManyBody.commute_placeAlong_of_disjoint _ ?_ _ _
        rw [Finset.disjoint_left]
        rintro _ h1 h2
        obtain ⟨u, -, rfl⟩ := mem_map.1 h1
        obtain ⟨j, -, hj⟩ := mem_map.1 h2
        exact hq ⟨j, hj⟩
      rw [hoff q hq, mulVec_mulVec, hc.eq, ← mulVec_mulVec, hI4 q]
  · intro q L' hL' hp'
    have hL'mem := List.mem_of_find?_eq_some hL'
    have hqL' : q ∈ (C.frag.op L').support := by simpa using List.find?_some hL'
    by_cases hq : ∃ j, (C.frag.op L).qubit j = q
    · obtain ⟨j, rfl⟩ := hq
      exact absurd hp' ((List.pairwise_cons.1 (hpw _)).1 L' hL'mem (hLsupp j) hqL').1
    · have hqL : q ∉ (C.frag.op L).support := fun hs => hq (by simpa [Op.support] using hs)
      rw [hfst q hq]
      exact hI5 q L' (by rw [List.find?_cons_of_neg (by simpa using hqL)]; exact hL') hp'

/-- At the end, the squared norm of the encoded vector is the weight times the squared norm of
the simulated vector. -/
theorem inv_vecNormSq_eq {f : C.Q → Symp G.toGadgets.B F2} {c : ℝ}
    {Φ : (G.toGadgets.EncQ C → F2) → ℂ} {ψ : (C.Q → μ → F2) → ℂ} (h : H.Inv (C := C) [] f c Φ ψ) :
    vecNormSq Φ = c * vecNormSq ψ := by
  obtain ⟨-, -, D, ω, hE, hI1, -, -, hI4, -⟩ := h
  exact hE.vecNormSq_eq (vanishOff_regEnc ω ψ D fun q b hqb => (hI1 q b hqb).2) hI4

include H in
/-- **Noiseless simulation of a register along the decoder**: for a well-formed circuit, the
ideal law of the records of the encoded circuit decoded to the outcomes `r₀` is the squared norm
of the simulated branch `r₀`, every location acting on every logical qubit of its blocks. -/
theorem sum_rdecode_recLaw (hC : C.frag.WellFormed) (r₀ : C.Loc → μ → F2) :
    ∑ s₁ with G.rdecode C s₁ = r₀, (G.toGadgets.compile C).frag.recLaw s₁ =
      vecNormSq (listOp (fun L => (C.frag.op L).laneMat (r₀ L)) C.frag.order *ᵥ
        regVac (μ → F2) C.Q) := by
  have hrun := sum_runOut (G.rframeStep C) (fun L b => (C.frag.op L).laneMat b)
    (G.toGadgets.rectOp C) H.wt H.Inv (fun L ℓ f c Φ ψ x h => H.inv_step L ℓ f c Φ ψ x h)
    (fun _ _ _ _ h => H.inv_vecNormSq_eq h) (fun L f b hb => H.sum_wt L f b hb) C.frag.order
    C.frag.nodup _ _ _ _ (H.inv_init hC) (fun _ => 0) r₀ (fun _ _ => 0)
  have hall : agreeOff C.frag.order (fun _ _ => 0 : ∀ L : C.Loc,
      G.toGadgets.RectLoc (C.frag.op L).kind → F2) = univ :=
    eq_univ_of_forall fun s => mem_filter.2 ⟨mem_univ _, fun L hL => absurd (C.frag.mem_order L) hL⟩
  rw [hall, ite_eq_left fun L hL => absurd (C.frag.mem_order L) hL, one_mul] at hrun
  refine (Finset.sum_filter _ _).trans (Eq.trans ?_ hrun)
  refine Fintype.sum_equiv
    (Equiv.piCurry fun (L : C.Loc) (_ : G.toGadgets.RectLoc (C.frag.op L).kind) => F2)
    _ _ fun s => ?_
  have h1 := (G.toGadgets.compile C).frag.recLaw_eq_vecNormSq s
  have h2 := G.toGadgets.locOp_compile C s
  exact if_congr Iff.rfl (h1.trans (by rw [h2]; rfl)) rfl

end IsLogical

/-- **Noiseless simulation of a register from logical register gadgets** (Yamasaki–Koashi,
arXiv:2207.08826v3, the encoded gadgets of `Q_{r_l}` simulate the logical circuit on all the
`K_{r_l}` logical qubits of a block; Aliferis–Gottesman–Preskill, quant-ph/0504218, §3): for
every well-formed register circuit, the noiseless decoded record law of a lane is the product of
the logical record laws of its logical qubits. This is the field `law` of
`RGadgets.RCertificateT` and of `RGadgets.IsLaneFT`. -/
theorem IsLogical.law (H : G.IsLogical) {κ Out' : Type} (C' : RCirc (μ × κ) Out')
    (hC : C'.frag.WellFormed) (s₀ : μ → C'.Loc → F2) :
    ∑ s₁ with G.decodeLane C' s₁ = s₀,
      (G.toGadgets.encFrag C'.base).recLaw s₁ = ∏ a, C'.frag.recLaw (s₀ a) := by
  have hC' : C'.base.frag.WellFormed := hC
  have key : ∀ s₁, G.decodeLane C' s₁ = s₀ ↔ G.rdecode C'.base s₁ = fun L a => s₀ a L := by
    intro s₁
    rw [decodeLane_eq_rdecode]
    constructor
    · intro h
      funext L a
      exact congrFun (congrFun h a) L
    · intro h
      funext a L
      exact congrFun (congrFun h L) a
  rw [filter_congr fun s₁ _ => key s₁]
  exact (H.sum_rdecode_recLaw hC' _).trans (C'.frag.vecNormSq_listOp_laneMat s₀)

end RGadgets

end FTQCLean.Tower
