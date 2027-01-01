/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.IdleRegister
import FTQCLean.FT.ExRec.SharedEnvironment.Tower
import FTQCLean.FT.Generic.Kit.UnivDistill

/-!
# Theorem 14.6 with an environment shared by the gadgets, for kits with fragile shapes

One level of the threshold theorem for the noise in which the gadget locations reach common
environment blocks (`FTQCLean.FT.ExRec.SharedEnvironment.Tower`), for a kit between two alphabets
whose shapes may be fragile, such as the injection of a magic state: the rates of the ordinary and
of the fragile locations are mapped by `fragStep`.

At the simulated circuit no code is left, and the environment blocks are an idle register next to
the circuit. Counted to the environment, they give a realization of the circuit alone with one
environment shared by all its locations. So a circuit that tolerates fragile faults with a shared
environment, such as a distillation program, tolerates them with environment blocks.

## Main definitions

* `SegLevel.cmLevelEnvF`: a level with environment blocks and fragile locations as a level between
  two noisy circuits.

## Main statements

* `Kit.profileReducesF_env`: **Theorem 14.6** with an environment shared by the gadgets and with
  fragile shapes.
* `Kit.ESpec.noisy_realizedIn_noisyShared`, `Kit.ESpec.kindTol_of_sharedTol`: the noise with
  environment blocks is noise with one shared environment on the circuit without them, and what is
  tolerated with the latter is tolerated with the former.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.2, 10.5, 14.1, Lemma 14.5, Theorem 14.6, Sections 13.5, 14.7.6.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip Compile MalignantEnumerator

/-! ### One level -/

section Level

variable {Out : Type} [Fintype Out] [DecidableEq Out]
  {n : ℕ} {B Lb M : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  [Fintype M] [DecidableEq M]
  {Lk : Type} [Fintype Lk] [DecidableEq Lk]
  {n' : ℕ} {B' Lb' M' : Type} [Fintype B'] [DecidableEq B'] [Fintype Lb'] [DecidableEq Lb']
  [Fintype M'] [DecidableEq M']
  {C : CMCircuit n (B → Lb) M Out} {Λ : Layout n B Lk}
  {C' : CMCircuit n' (B' → Lb') M' Out} {blk' : Fin (n' + 2) → Finset B'}
  {W Le Lg Rb : Type} [Fintype W] [DecidableEq W] [Fintype Le] [DecidableEq Le] [Fintype Lg]
  [DecidableEq Lg] [Fintype Rb] [DecidableEq Rb] (H : SegLevel C Λ C' blk' W Le Lg Rb)
  {En : Finset B} {t : ℕ} [Nonempty B']

/-- **A level with environment blocks and fragile locations as a level between the two noisy
circuits** (Gottesman, Lemma 14.5 and Theorem 14.1 with Definitions 10.5, 14.1 and Section 13.5):
the noise reaching the environment blocks through their environments only on the compiled circuit is
such noise on the simulated circuit, whose faulty locations are those of Procedure 14.1 and those
with a faulty fragile gadget location. -/
noncomputable def SegLevel.cmLevelEnvF {frag : Fin (n + 2) → Finset Lg}
    (hft : H.IsFTEF t frag En) (hlay : H.IsEnvLayout En) :
    CMLevelF (C'.noisyEnvAny blk' (H.envSys En)) (C.noisyEnvAny Λ.blk En) Λ.W t Le Lg where
  e := H.e
  frag := frag
  sim {F'} (r : C'.AnyEnvRealization blk' (H.envSys En) F') :=
    H.exists_envView hlay r (H.bad t F') _ fun _ hj =>
      H.correctAt_env hft hlay r (fun h => hj (mem_union_left _ h)) fun a ha x hx he =>
        hj (mem_union_right _ (mem_filter.2 ⟨mem_univ _, a, ha, mem_map.2 ⟨x, hx, he⟩⟩))

omit [Fintype M] [DecidableEq M] [Fintype M'] [DecidableEq M'] [Nonempty B'] in
/-- An exRec of a level with environment blocks contains at most the locations of the exRec
without them. -/
theorem SegLevel.card_exRecPre_envE_le {X : Type} [Fintype X] [DecidableEq X]
    {T : Finset (Fin (n + 2))} {𝒩' : NoisyCircuit.{0, 0, 1} (Fin (n' + 2)) Out}
    {𝒩 : NoisyCircuit.{0, 0, 1} (Fin (n + 2)) Out}
    (H' : CMLevelF 𝒩' 𝒩 (Λ.addEnv X T).W t Le Lg) (he : H'.e = H.envE X T) (j : Fin (n + 2)) :
    #(H'.exRecPre j) ≤ #(Λ.W.exRec (Le := Le) (Lg := fun _ => Lg) j fun _ => false) := by
  refine le_trans (card_le_card fun x hx => ?_)
    (H.card_filter_envE_exRec_le (X := X) (T := T) j)
  have h : H'.e x ∈ (Λ.addEnv X T).W.exRec (Le := Le) (Lg := fun _ => Lg) j fun _ => false :=
    FragLevel.mem_exRecPre_iff.1 hx
  rw [he] at h
  exact mem_filter.mpr ⟨mem_univ x, ((Λ.addEnv X T).W.mem_exRec).mp h⟩

end Level

/-! ### Environment blocks as an idle register -/

section Idle

variable {n : ℕ} {B Lb M Out : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  {X : Type} [Fintype X] [DecidableEq X]

/-- **The circuit with idle environment blocks is the circuit next to an idle register.** -/
theorem addEnv_eq_addIdle (C : CMCircuit n (B → Lb) M Out) {φ : (X → Lb) → ℂ}
    (hφ : star φ ⬝ᵥ φ = 1) :
    C.addEnv X φ hφ = C.addIdle (Equiv.sumArrowEquivProdArrow B X Lb) hφ := by
  refine C.mk_eq_addIdle (Equiv.sumArrowEquivProdArrow B X Lb) hφ
    (gate := (C.addEnv X φ hφ).gate) (fun j m o => ?_) (C.addEnv X φ hφ).gate_proj
    (input := (C.addEnv X φ hφ).input) (fun _ => rfl) (C.addEnv X φ hφ).input_norm
    (read := (C.addEnv X φ hφ).read) fun _ _ => rfl
  ext x y
  change (if _ then C.gate j m o (x ∘ Sum.inl) (y ∘ Sum.inl) else 0) =
    C.gate j m o (x ∘ Sum.inl) (y ∘ Sum.inl) *
      (1 : Matrix (X → Lb) (X → Lb) ℂ) (x ∘ Sum.inr) (y ∘ Sum.inr)
  rw [Matrix.one_apply, mul_ite, mul_one, mul_zero]
  refine if_congr ⟨fun h => funext fun a => h (Sum.inr a) fun _ => Sum.inl_ne_inr, fun h b hb => ?_⟩
    rfl rfl
  rcases b with b | a
  · exact absurd rfl (hb b)
  · exact congrFun h a

omit [Fintype B] [Fintype Lb] [DecidableEq Lb] in
/-- **An operator on the blocks of a location that leaves the registers of the environment blocks
alone** acts, between two states of these registers, on the blocks of the location in the circuit
without environment blocks. -/
theorem isSupportedOn_sumElim [Fintype B] {blk : Fin (n + 2) → Finset B} {T : Finset (Fin (n + 2))}
    {j : Fin (n + 2)} {N : Matrix (B ⊕ X → Lb) (B ⊕ X → Lb) ℂ}
    (h : Matrix.IsSupportedOn (X := fun _ : B ⊕ X => Lb) N (envBlk X blk T j))
    (h' : Matrix.IsSupportedOn (X := fun _ : B ⊕ X => Lb) N
      (univ.map Function.Embedding.inr)ᶜ) (χ χ' : X → Lb) :
    Matrix.IsSupportedOn (X := fun _ : B => Lb)
      (fun σ τ => N (Sum.elim σ χ) (Sum.elim τ χ')) (blk j) := by
  refine ⟨fun σ τ ⟨v, hv, hne⟩ => h.1 _ _ ⟨Sum.inl v, fun hm => hv (inl_mem_envBlk.mp hm), hne⟩,
    fun σ τ σ' τ' h1 h2 h3 h4 => ?_⟩
  by_cases hχ : χ = χ'
  · subst hχ
    refine h.2 _ _ _ _ ?_ ?_ ?_ ?_ <;> rintro (v | x) hv
    · exact h1 v (inl_mem_envBlk.mp hv)
    · rfl
    · exact h2 v (inl_mem_envBlk.mp hv)
    · rfl
    · exact h3 v fun hm => hv (inl_mem_envBlk.mpr hm)
    · rfl
    · exact h4 v fun hm => hv (inl_mem_envBlk.mpr hm)
    · rfl
  · obtain ⟨x, hx⟩ := Function.ne_iff.mp hχ
    exact (h'.1 _ _ ⟨Sum.inr x, by simp, hx⟩).trans (h'.1 _ _ ⟨Sum.inr x, by simp, hx⟩).symm

variable [Fintype M] [DecidableEq M] [Fintype Out] [DecidableEq Out]

/-- A realization of a circuit next to idle environment blocks that reaches them through their
environments only, as a realization of the circuit with one shared environment. -/
theorem noisyEnvAny_addIdle_realizedIn (C : CMCircuit n (B → Lb) M Out) {φ : (X → Lb) → ℂ}
    (hφ : star φ ⬝ᵥ φ = 1) (blk : Fin (n + 2) → Finset B) (T : Finset (Fin (n + 2))) :
    ((C.addIdle (Equiv.sumArrowEquivProdArrow B X Lb) hφ).noisyEnvAny (envBlk X blk T)
      (univ.map Function.Embedding.inr)).RealizedIn (C.noisySharedAny blk) := by
  intro F (r : CMCircuit.AnyEnvRealization _ (envBlk X blk T) (univ.map Function.Embedding.inr) F)
  let r' := r.real.toViewRealization.absorbIdle (Equiv.refl ((X → Lb) × (B ⊕ X → r.Eb)))
  have key : ∀ j m k (u u' : (X → Lb) × (B ⊕ X → r.Eb)), Matrix.IsSupportedOn
      (X := fun _ : B => Lb) (fun σ τ => r.real.toViewRealization.op j ((C.addIdle
        (Equiv.sumArrowEquivProdArrow B X Lb) hφ).gate j m) k (Sum.elim σ u.1, u.2)
          (Sum.elim τ u'.1, u'.2)) (blk j) := fun j m k u u' => by
    have h1 := (r.real.toViewLocalRealization.loc_local j m k).isSupportedOn_slice u.2 u'.2
    have h2 := r.real.reg_off j m k u.2 u'.2
    exact isSupportedOn_sumElim h1 h2 u.1 u'.1
  have hm : r'.toUniv.Meets F (C.idealCond _) (C.regCond blk _) :=
    ⟨fun j hj m => r'.ideal j hj m, fun j m k u u' => key j m k u u'⟩
  have ho : r'.out = r.real.toViewRealization.out :=
    CMCircuit.ViewRealization.out_absorbIdle _ r.real.toViewRealization
  exact ⟨⟨⟨(X → Lb) × (B ⊕ X → r.Eb), inferInstance, inferInstance⟩, r'.toUniv, hm⟩, ho⟩

/-- **The noise reaching idle environment blocks through their environments only is noise with one
environment shared by all locations** (Gottesman, Definition 14.1): the environment blocks, with
their environments, belong to the shared environment. -/
theorem noisyEnvAny_addEnv_realizedIn (C : CMCircuit n (B → Lb) M Out) {φ : (X → Lb) → ℂ}
    (hφ : star φ ⬝ᵥ φ = 1) (blk : Fin (n + 2) → Finset B) (T : Finset (Fin (n + 2))) :
    ((C.addEnv X φ hφ).noisyEnvAny (envBlk X blk T)
      (univ.map Function.Embedding.inr)).RealizedIn (C.noisySharedAny blk) :=
  (congrArg (fun C' : CMCircuit n (B ⊕ X → Lb) M Out =>
    (C'.noisyEnvAny (envBlk X blk T) (univ.map Function.Embedding.inr)).RealizedIn
      (C.noisySharedAny blk)) (addEnv_eq_addIdle C hφ)).mpr
        (noisyEnvAny_addIdle_realizedIn C hφ blk T)

end Idle

namespace Kit

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {Out : Type} [Fintype Out]
  [DecidableEq Out]

/-! ### The circuit without its environment blocks -/

namespace ESpec

variable (e : ESpec A Out)

/-- **A realization of the circuit with environment blocks is a realization of the circuit with one
environment shared by all its locations** (Gottesman, Definition 14.1). -/
theorem noisy_realizedIn_noisyShared : e.noisy.RealizedIn e.spec.noisyShared :=
  noisyEnvAny_addEnv_realizedIn e.spec.circ.cm e.hφ e.spec.circ.layout.blk e.T

variable {e}

/-- **What a circuit tolerates with one environment shared by all its locations it tolerates with
environment blocks** (Gottesman, Definition 14.1 with Section 13.5), whatever these blocks, their
state and the locations that reach them. -/
theorem kindTol_of_sharedTol {fr : A.Sh → Bool} {x η : ℝ} {τ : Out → ℝ}
    (h : e.spec.SharedTol fr x η τ) :
    e.noisy.KindTol (fun L => fr (e.spec.circ.prog.sh L)) x η τ :=
  NoisyCircuit.KindTol.of_realizedIn h e.noisy_realizedIn_noisyShared

end ESpec

/-! ### One level of a kit -/

section Table

variable {Lb' : Type} [Fintype Lb'] [DecidableEq Lb'] {A' : Alphabet Lb'} {W Sc Rb : Type}
  [Fintype W] [DecidableEq W] [Fintype Rb] [DecidableEq Rb] [Inhabited Lb] [Nonempty W]
  [Fintype Sc] [DecidableEq Sc] (K : Kit A' A W Sc Rb)

/-- The simulation of a circuit with environment blocks, as a level between the two noisy circuits
whose fragile gadget locations are those of the gadgets of the fragile shapes. -/
theorem exists_cmLevelEnvF {t : ℕ} {fr' : A'.Sh → Bool} (hK : K.IsFTF t fr') (e : ESpec A' Out) :
    ∃ E, E = univ.map Function.Embedding.inr ∧ ∃ H : CMLevelF
      ((K.eft e).circ.noisyEnvAny (K.eft e).layout.blk E) e.noisy e.layout.W t (Fin (K.ne + 2))
        (Fin K.glen),
      H.e = (K.level e.spec.circ).envE e.X e.T ∧
        H.frag = fun j => if fr' (e.spec.circ.prog.sh j) = true then univ else ∅ := by
  have hne : Nonempty ((K.eft e).spec.B ⊕ (K.eft e).X) := ⟨Sum.inl (Classical.arbitrary _)⟩
  exact ⟨_, SegLevel.envSys_addEnv (K.level e.spec.circ) e.X e.φ e.hφ e.T,
    (K.envLvl e).cmLevelEnvF (K.isFTEF_level_addEnv _ _ _ _ _ hK)
      (SegLevel.isEnvLayout_addEnv (K.level e.spec.circ) e.X e.φ e.hφ e.T), rfl, rfl⟩

/-- **Theorem 14.6 for a kit with fragile shapes and an environment shared by the gadgets**
(Gottesman, Theorem 14.6 with two kinds of locations, Section 14.7.6, and Definition 14.1): noise of
rates `r false` on the ordinary and `r true` on the fragile locations of the simulation of a circuit
with environment blocks, reaching these blocks through their environments only, is such noise on the
circuit, with the ordinary rate `C q ^ (t + 1)` and the fragile rate `x + glen q + C q ^ (t + 1)`
for `q = r false` and `x = r true`, `C = Kit.exC`. The locations of the EC gadgets reach the
environments of their own block only. -/
theorem profileReducesF_env {t : ℕ} {fr' : A'.Sh → Bool} {fr : A.Sh → Bool} (hK : K.IsFTF t fr')
    (hF : K.FragLocal fr' fr) (e : ESpec A' Out) (I : Type*) [Fintype I] {r : Bool → ℝ}
    (hr : 0 ≤ r) :
    ProfileReduces I (K.eft e).noisy e.noisy (fun L => fr ((K.eft e).spec.circ.prog.sh L))
      (fun j => fr' (e.spec.circ.prog.sh j)) r (fragStep (K.exC t) K.glen t r) := by
  obtain ⟨E, hE, Hl, he, hf⟩ := K.exists_cmLevelEnvF hK e
  subst hE
  exact K.profileReduces_of_cmLevelF e.spec.circ Hl (fun j => congrFun hf j)
    (fun x j a => by rw [he]; exact ⟨fun h => (envSite e.T e.X).injective
      (h.trans (envSite_gad j a).symm), fun h => (congrArg (envSite e.T e.X) h).trans
        (envSite_gad j a)⟩)
    (fun j => ((K.level e.spec.circ).card_exRecPre_envE_le Hl he j).trans
      (K.card_exRec_layout_le e.spec.circ j))
    hF.ec hF.gad hF.one I hr

end Table

end Kit

end HilbertMB
