/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Gadgets.ErrorCorrection

/-!
# Syndrome-linear error correction

The rule of an error-correction fragment decodes the record, so it is not additive, and ECRP and
ECCP do not reduce to single faults for `t ≥ 2`. For error correction that measures one syndrome
and applies a correction computed from it (Steane and Knill error correction, Gottesman,
Sections 12.3–12.4), the output on an input error `e` with faults `F` has the form

  `ecOut T e F = e + ρ F + corr (syn e + σ F)`,

with `syn` the syndrome of an error, `ρ` and `σ` additive in the faults (the error left on the
block and the flip of the measured syndrome) and `corr` a decoder with `syn (corr (syn e)) =
syn e` (`Frag.IsSynLinear`). Then `e + corr (syn e)` lies in the normalizer, and so does
`corr u + corr v + corr (u + v)` for syndromes `u`, `v`. Hence the output is an element of the
normalizer plus `ρ F + corr (σ F)`, which does not depend on the input
(`Frag.IsSynLinear.ecOut_eq_add`):

* ECRP reduces to the input-free check `PassesFilter V s (ρ F + corr (σ F))` for every branch
  with `s ≤ t` faults (`Frag.IsSynLinear.isECRP`);
* ECCP reduces to `Decodes V t (f + ρ F + corr (syn f + σ F)) 0` for every input error `f` and
  branch with `wt f + s ≤ t` (`Frag.IsSynLinear.isECCP`): the input error acts as faults at
  virtual input locations.

Both depend on the faults only through the *signature* `(σ F, ρ F)`, which is additive. So the
signatures of the branches with `s` faults are `s`-fold sums of the signatures of single faults,
and those of input errors of weight `r` are `r`-fold sums of the signatures `(syn g, g)` of
errors of weight one (`Frag.mem_sumPow_singleSigs`, `Symp.mem_sumPow_weightOne`). Checking the
two conditions on these Minkowski sums suffices (`Frag.isECRP_of_sigs`, `Frag.isECCP_of_sigs`);
a checker evaluates them on deduplicated finite sets of signatures, with one lookup per signature.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definitions 10.16–10.18,
Sections 12.3 (Steane error correction) and 12.4 (Knill error correction);
Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §9 (gadgets for codes correcting `t` errors).

## Main definitions

* `FTQCLean.Tower.Frag.IsSynLinear`: the syndrome-linear form of an error-correction fragment.
* `FTQCLean.Tower.Frag.sigs`, `FTQCLean.Tower.Frag.inSigs`: the signatures of single faults and of
  input errors of weight one.

## Main statements

* `FTQCLean.Tower.Frag.isSynLinear_of_rule`: the syndrome-linear form from a rule that reads a
  syndrome of the record.
* `FTQCLean.Tower.Frag.IsSynLinear.ecOut_eq_add`: the output modulo the normalizer does not depend
  on the input.
* `FTQCLean.Tower.Frag.IsSynLinear.isECRP`, `FTQCLean.Tower.Frag.IsSynLinear.isECCP`,
  `FTQCLean.Tower.Frag.IsSynLinear.isFTEC`: ECRP and ECCP from input-free checks.
* `FTQCLean.Tower.Frag.isECRP_of_sigs`, `FTQCLean.Tower.Frag.isECCP_of_sigs`,
  `FTQCLean.Tower.Frag.isFTEC_of_sigs`: ECRP and ECCP from checks on Minkowski sums of
  signatures.
-/

open Finset PauliFrame

namespace FTQCLean.Tower

/-- The restriction of a frame to the blocks, as an additive map. -/
def restrictHom {κ X : Type} : Symp (κ ⊕ X) F2 →+ Symp κ F2 where
  toFun := restrictInl
  map_zero' := restrictInl_zero
  map_add' := restrictInl_add

@[simp] theorem restrictHom_apply {κ X : Type} (v : Symp (κ ⊕ X) F2) :
    restrictHom v = restrictInl v := rfl

namespace Frag

variable {κ X : Type} [Fintype κ] [DecidableEq κ] [Fintype X] [DecidableEq X]
  {P : Frag (κ ⊕ X)} {T : (P.Loc → F2) → Symp κ F2} {V : Submodule F2 (Symp κ F2)}
  {U : Type} [AddCommGroup U] [Module F2 U]

/-- **Syndrome-linear error correction**: the output of the error-correction fragment `P` with
rule `T` on the input error `e` with faults `F` is `e + ρ F + corr (syn e + σ F)`, where `syn` is
a syndrome map whose kernel is the normalizer of `V`, `ρ` and `σ` are additive in the faults,
`σ F` is a syndrome, and the decoder `corr` returns an error with the syndrome of every
syndrome. -/
structure IsSynLinear (P : Frag (κ ⊕ X)) (T : (P.Loc → F2) → Symp κ F2)
    (V : Submodule F2 (Symp κ F2)) (syn : Symp κ F2 →+ U) (corr : U → Symp κ F2)
    (ρ : (P.Loc → Symp (κ ⊕ X) F2) →+ Symp κ F2) (σ : (P.Loc → Symp (κ ⊕ X) F2) →+ U) :
    Prop where
  /-- The output: the input, the error of the faults, and the correction of the syndrome. -/
  out_eq : ∀ e F, P.ecOut T e F = e + ρ F + corr (syn e + σ F)
  /-- The decoder returns an error with the given syndrome. -/
  syn_corr : ∀ e, syn (corr (syn e)) = syn e
  /-- The measured syndrome of the faults is a syndrome. -/
  σ_mem : ∀ F, ∃ e, syn e = σ F
  /-- The errors of trivial syndrome are the normalizer. -/
  ker_syn : ∀ e, syn e = 0 → e ∈ Symp.dual V
  /-- The normalizer has trivial syndrome. -/
  syn_dual : ∀ n ∈ Symp.dual V, syn n = 0

theorem add_self_U (u : U) : u + u = 0 := ZModModule.add_self u

omit [Module F2 U] in
/-- **The syndrome-linear form from a rule that reads a syndrome.** If the fault-free fragment
leaves its input unchanged, and the rule is an additive part `lin` plus a decoder applied to an
additive syndrome `σ₀` of the record, where the flip of an input error `e` has syndrome `syn e`
and no additive part, the output has the syndrome-linear form with `ρ` the error of the faults
on the block plus the additive part of their flip, and `σ` the syndrome of their flip. -/
theorem isSynLinear_of_rule (hin : ∀ e, restrictInl (P.outFrame (extendInl e) 0) = e)
    {syn : Symp κ F2 →+ U} {corr : U → Symp κ F2} (lin : (P.Loc → F2) →+ Symp κ F2)
    (σ₀ : (P.Loc → F2) →+ U) (hT : ∀ x, T x = lin x + corr (σ₀ x))
    (hσ : ∀ e, σ₀ (P.flipIn (extendInl e) 0) = syn e)
    (hlin : ∀ e, lin (P.flipIn (extendInl e) 0) = 0)
    (hsc : ∀ e, syn (corr (syn e)) = syn e) (hσm : ∀ F, ∃ e, syn e = σ₀ (P.flipIn 0 F))
    (hker : ∀ e, syn e = 0 → e ∈ Symp.dual V) (hdual : ∀ n ∈ Symp.dual V, syn n = 0) :
    P.IsSynLinear T V syn corr
      ((restrictHom.comp P.faultFrameHom) + lin.comp P.faultFlipHom) (σ₀.comp P.faultFlipHom) where
  out_eq e F := by
    rw [ecOut, P.outFrame_split, P.flipIn_split, restrictInl_add, hin, hT, map_add, map_add, hσ,
      hlin]
    simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, faultFrameHom_apply,
      faultFlipHom_apply, restrictHom_apply]
    abel
  syn_corr := hsc
  σ_mem := hσm
  ker_syn := hker
  syn_dual := hdual

variable {syn : Symp κ F2 →+ U} {corr : U → Symp κ F2}
  {ρ : (P.Loc → Symp (κ ⊕ X) F2) →+ Symp κ F2} {σ : (P.Loc → Symp (κ ⊕ X) F2) →+ U}

namespace IsSynLinear

variable (h : P.IsSynLinear T V syn corr ρ σ)
include h

theorem add_corr_mem (e : Symp κ F2) : e + corr (syn e) ∈ Symp.dual V :=
  h.ker_syn _ (by rw [map_add, h.syn_corr, add_self_U])

theorem corr_add_mem (a b : Symp κ F2) :
    corr (syn a) + corr (syn b) + corr (syn a + syn b) ∈ Symp.dual V := by
  refine h.ker_syn _ ?_
  rw [map_add, map_add, h.syn_corr, h.syn_corr, ← map_add, h.syn_corr, map_add]
  f2_abel

/-- **The output modulo the normalizer does not depend on the input**: it is an element of the
normalizer plus `ρ F + corr (σ F)`. -/
theorem ecOut_eq_add (e : Symp κ F2) (F : P.Loc → Symp (κ ⊕ X) F2) :
    ∃ n ∈ Symp.dual V, P.ecOut T e F = n + (ρ F + corr (σ F)) := by
  obtain ⟨b, hb⟩ := h.σ_mem F
  refine ⟨(e + corr (syn e)) + (corr (syn e) + corr (syn b) + corr (syn e + syn b)),
    add_mem (h.add_corr_mem e) (h.corr_add_mem e b), ?_⟩
  rw [h.out_eq, ← hb]
  f2_abel

/-- **ECRP of syndrome-linear error correction from an input-free check** (Gottesman,
Definition 10.17, any `t`): every branch with `s ≤ t` faults leaves `ρ F + corr (σ F)` passing the
`s`-filter. -/
theorem isECRP (t : ℕ)
    (hrp : ∀ F, P.Adm univ F → P.nFaults F ≤ t →
      PassesFilter V (P.nFaults F) (ρ F + corr (σ F))) :
    (P.ecGadget T).IsECRP V t := by
  intro e φ hφ
  change PassesFilter V (P.nFaults φ.val) (P.ecOut T e φ.val)
  obtain ⟨n, hn, he⟩ := h.ecOut_eq_add e φ.val
  rw [he, add_comm]
  exact (hrp φ.val φ.property hφ).add_mem_dual hn

omit [Module F2 U] in
/-- **ECCP of syndrome-linear error correction** (Gottesman, Definition 10.18, any `t`): for every
input error `f` and branch with `wt f + s ≤ t`, the frame `f + ρ F + corr (syn f + σ F)` is at
most `t` errors away from the stabilizer space. -/
theorem isECCP (hiso : V ≤ Symp.dual V) (t : ℕ)
    (hcp : ∀ f F, P.Adm univ F → Symp.weight f + P.nFaults F ≤ t →
      Decodes V t (f + ρ F + corr (syn f + σ F)) 0) :
    (P.ecGadget T).IsECCP V t := by
  intro r e l φ hl ⟨f, hf, hn⟩ hr
  change r + P.nFaults φ.val ≤ t at hr
  change Decodes V t (P.ecOut T e φ.val) l
  have hse : syn e = syn f := by
    have : e = (e + f + l) + f + l := by f2_abel
    rw [this, map_add, map_add, h.syn_dual _ (hiso hn), h.syn_dual _ hl, zero_add, add_zero]
  obtain ⟨g, hg, hgV⟩ := hcp f φ.val φ.property (by omega)
  refine ⟨g, hg, ?_⟩
  rw [h.out_eq, hse]
  have : e + ρ φ.val + corr (syn f + σ φ.val) + g + l =
      (e + f + l) + (f + ρ φ.val + corr (syn f + σ φ.val) + g + 0) := by f2_abel
  rw [this]
  exact V.add_mem hn hgV

/-- **ECRP and ECCP of syndrome-linear error correction** from the two input-free checks. -/
theorem isFTEC (hiso : V ≤ Symp.dual V) (t : ℕ)
    (hrp : ∀ F, P.Adm univ F → P.nFaults F ≤ t →
      PassesFilter V (P.nFaults F) (ρ F + corr (σ F)))
    (hcp : ∀ f F, P.Adm univ F → Symp.weight f + P.nFaults F ≤ t →
      Decodes V t (f + ρ F + corr (syn f + σ F)) 0) :
    (P.ecGadget T).IsFTEC V t :=
  ⟨h.isECRP t hrp, h.isECCP hiso t hcp⟩

end IsSynLinear

/-! ### Signatures -/

/-- The signature of a branch: the measured syndrome and the error of its faults. -/
def sigHom (ρ : (P.Loc → Symp (κ ⊕ X) F2) →+ Symp κ F2) (σ : (P.Loc → Symp (κ ⊕ X) F2) →+ U) :
    (P.Loc → Symp (κ ⊕ X) F2) →+ U × Symp κ F2 :=
  σ.prod ρ

/-- The signatures of the single faults. -/
def sigs (P : Frag (κ ⊕ X)) (ρ : (P.Loc → Symp (κ ⊕ X) F2) →+ Symp κ F2)
    (σ : (P.Loc → Symp (κ ⊕ X) F2) →+ U) : Set (U × Symp κ F2) :=
  P.singleSigs (sigHom ρ σ)

/-- The signatures `(syn g, g)` of the input errors of weight one. -/
def inSigs (syn : Symp κ F2 →+ U) : Set (U × Symp κ F2) :=
  {x | ∃ g, Symp.weight g = 1 ∧ x = (syn g, g)}

/-- **ECRP from signatures** (any `t`): for every `s ≤ t`, every `s`-fold sum `(u, v)` of
signatures of single faults has `v + corr u` passing the `s`-filter. -/
theorem isECRP_of_sigs (h : P.IsSynLinear T V syn corr ρ σ) (t : ℕ)
    (hrp : ∀ s ≤ t, ∀ x ∈ sumPow (P.sigs ρ σ) s, PassesFilter V s (x.2 + corr x.1)) :
    (P.ecGadget T).IsECRP V t :=
  h.isECRP t fun F hF hFt => hrp _ hFt (sigHom ρ σ F) (P.mem_sumPow_singleSigs _ F hF)

omit [Module F2 U] in
/-- **ECCP from signatures** (any `t`): for every `n ≤ t`, every `n`-fold sum `(u, v)` of
signatures of single faults and of input errors of weight one has `v + corr u` at most `t` errors
away from the stabilizer space. -/
theorem isECCP_of_sigs (h : P.IsSynLinear T V syn corr ρ σ) (hiso : V ≤ Symp.dual V) (t : ℕ)
    (hcp : ∀ n ≤ t, ∀ x ∈ sumPow (inSigs syn ∪ P.sigs ρ σ) n, Decodes V t (x.2 + corr x.1) 0) :
    (P.ecGadget T).IsECCP V t := by
  refine h.isECCP hiso t fun f F hF hfF => ?_
  have hin : (syn f, f) ∈ sumPow (inSigs syn ∪ P.sigs ρ σ) (Symp.weight f) :=
    sumPow_mono Set.subset_union_left _ (Symp.mem_sumPow_weightOne (syn.prod (.id _)) f)
  have hF' : sigHom ρ σ F ∈ sumPow (inSigs syn ∪ P.sigs ρ σ) (P.nFaults F) :=
    sumPow_mono Set.subset_union_right _ (P.mem_sumPow_singleSigs _ F hF)
  have := hcp _ hfF _ (add_mem_sumPow hin hF')
  simpa [sigHom, add_assoc] using this

/-- **ECRP and ECCP from signatures** (any `t`). -/
theorem isFTEC_of_sigs (h : P.IsSynLinear T V syn corr ρ σ) (hiso : V ≤ Symp.dual V) (t : ℕ)
    (hrp : ∀ s ≤ t, ∀ x ∈ sumPow (P.sigs ρ σ) s, PassesFilter V s (x.2 + corr x.1))
    (hcp : ∀ n ≤ t, ∀ x ∈ sumPow (inSigs syn ∪ P.sigs ρ σ) n, Decodes V t (x.2 + corr x.1) 0) :
    (P.ecGadget T).IsFTEC V t :=
  ⟨isECRP_of_sigs h t hrp, isECCP_of_sigs h hiso t hcp⟩

end Frag

end FTQCLean.Tower
