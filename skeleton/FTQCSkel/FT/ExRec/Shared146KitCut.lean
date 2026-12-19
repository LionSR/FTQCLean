/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.ExRec.Shared146EnvLevel
import FTQCLean.FT.Generic.KitCut

/-!
# The gadgets of a kit inside a compiled circuit with a shared environment

The circuit compiled from a kit of gadgets (`HilbertMB.Kit.compile`) is given extra idle
systems `Y`, the physical systems of environment blocks (`CMCircuit.addEnv`). In a realization
whose locations act on their systems and reach systems of `Y` through their environments only
(`CMCircuit.EnvRealization`), the Kraus operators of the locations of one gadget are operators
on the systems of the gadget, their environments, and the environments of the systems of `Y`
they reach, placed. They form a realization of the gadget alone, whose environment is that of
its systems together with the shared one. An EC gadget reaches no system of `Y` and is a
realization of the EC gadget alone with the environments of its block.

## Main definitions and statements

* `Kit.placeEnv`: an operator on systems, their environments and a shared environment, placed.
* `Kit.exists_alone_gad_env`, `Kit.exists_alone_ec_env`: the gadget of a location and the EC
  gadget of a link inside the compiled circuit with a shared environment.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.2, 10.3, 10.5, 14.1, Section 14.4.2.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip Compile

namespace Kit

section EnvConfig

variable {L V Z V' E : Type} {ι : V ↪ V'} {κ : Z ↪ V'}

/-- **Two configurations agree outside the part read by `placeEnv ι κ`**: their registers off
the systems `ι V`, their environments off the systems `ι V` and `κ Z`. -/
private def OffEq (ι : V ↪ V') (κ : Z ↪ V') (p q : (V' → L) × (V' → E)) : Prop :=
  (∀ b, (∀ a, ι a ≠ b) → p.1 b = q.1 b) ∧ (∀ b, (∀ a, ι a ≠ b) → (∀ z, κ z ≠ b) → p.2 b = q.2 b)

/-- The part of a configuration read by `placeEnv ι κ`: the registers and environments of the
systems `ι V` and the environments of the systems `κ Z`. -/
private def envRes (ι : V ↪ V') (κ : Z ↪ V') (p : (V' → L) × (V' → E)) :
    (V → L) × ((V → E) × (Z → E)) :=
  (p.1 ∘ ι, (p.2 ∘ ι, p.2 ∘ κ))

/-- A configuration of the part read by `placeEnv ι κ`, completed by `d` elsewhere. -/
private noncomputable def envExt (ι : V ↪ V') (κ : Z ↪ V') (d : (V' → L) × (V' → E))
    (x : (V → L) × ((V → E) × (Z → E))) : (V' → L) × (V' → E) :=
  (Function.extend ι x.1 d.1, Function.extend ι x.2.1 (Function.extend κ x.2.2 d.2))

/-- Agreement outside the read part is symmetric. -/
private theorem OffEq.symm {p q : (V' → L) × (V' → E)} (h : OffEq ι κ p q) : OffEq ι κ q p :=
  ⟨fun b hb => (h.1 b hb).symm, fun b hb hb' => (h.2 b hb hb').symm⟩

/-- Agreement outside the read part is transitive. -/
private theorem OffEq.trans {p q r : (V' → L) × (V' → E)} (h : OffEq ι κ p q)
    (h' : OffEq ι κ q r) : OffEq ι κ p r :=
  ⟨fun b hb => (h.1 b hb).trans (h'.1 b hb),
    fun b hb hb' => (h.2 b hb hb').trans (h'.2 b hb hb')⟩

/-- The register of a completed configuration on the systems `ι V`. -/
private theorem envExt_fst_ι (d : (V' → L) × (V' → E)) (x : (V → L) × ((V → E) × (Z → E)))
    (a : V) : (envExt ι κ d x).1 (ι a) = x.1 a :=
  ι.injective.extend_apply _ _ a

/-- The environment of a completed configuration on the systems `ι V`. -/
private theorem envExt_snd_ι (d : (V' → L) × (V' → E)) (x : (V → L) × ((V → E) × (Z → E)))
    (a : V) : (envExt ι κ d x).2 (ι a) = x.2.1 a :=
  ι.injective.extend_apply _ _ a

/-- The register of a completed configuration off the systems `ι V`. -/
private theorem envExt_fst_of {d : (V' → L) × (V' → E)} (x : (V → L) × ((V → E) × (Z → E)))
    {b : V'} (hb : ∀ a, ι a ≠ b) : (envExt ι κ d x).1 b = d.1 b :=
  Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hb a ha

/-- The environment of a completed configuration on the systems `κ Z`. -/
private theorem envExt_snd_κ (hd : ∀ a z, ι a ≠ κ z) (d : (V' → L) × (V' → E))
    (x : (V → L) × ((V → E) × (Z → E))) (z : Z) : (envExt ι κ d x).2 (κ z) = x.2.2 z := by
  change Function.extend ι x.2.1 (Function.extend κ x.2.2 d.2) (κ z) = _
  rw [Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hd a z ha, κ.injective.extend_apply]

/-- The environment of a completed configuration off the systems `ι V` and `κ Z`. -/
private theorem envExt_snd_of {d : (V' → L) × (V' → E)} (x : (V → L) × ((V → E) × (Z → E)))
    {b : V'} (hb : ∀ a, ι a ≠ b) (hb' : ∀ z, κ z ≠ b) : (envExt ι κ d x).2 b = d.2 b := by
  change Function.extend ι x.2.1 (Function.extend κ x.2.2 d.2) b = _
  rw [Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hb a ha,
    Function.extend_apply' _ _ _ fun ⟨z, hz⟩ => hb' z hz]

/-- A system of `V'` is in `ι V`, in `κ Z`, or in neither. -/
private theorem site_cases (b : V') :
    (∃ a, ι a = b) ∨ (∃ z, κ z = b) ∨ ((∀ a, ι a ≠ b) ∧ ∀ z, κ z ≠ b) := by
  by_cases h : ∃ a, ι a = b
  · exact .inl h
  · by_cases h' : ∃ z, κ z = b
    · exact .inr (.inl h')
    · push Not at h h'
      exact .inr (.inr ⟨h, h'⟩)

/-- The completed configuration restricts to the given part. -/
private theorem envRes_envExt (hd : ∀ a z, ι a ≠ κ z) (d : (V' → L) × (V' → E))
    (x : (V → L) × ((V → E) × (Z → E))) : envRes ι κ (envExt ι κ d x) = x :=
  Prod.ext (funext (envExt_fst_ι (κ := κ) d x))
    (Prod.ext (funext (envExt_snd_ι (κ := κ) d x)) (funext (envExt_snd_κ hd d x)))

/-- The completed configuration agrees with `d` outside the read part. -/
private theorem offEq_envExt (d : (V' → L) × (V' → E)) (x : (V → L) × ((V → E) × (Z → E))) :
    OffEq ι κ d (envExt ι κ d x) :=
  ⟨fun _ hb => (envExt_fst_of x hb).symm, fun _ hb hb' => (envExt_snd_of x hb hb').symm⟩

/-- A configuration agreeing with `d` outside the read part is the completion of its part. -/
private theorem envExt_envRes (hd : ∀ a z, ι a ≠ κ z) {d p : (V' → L) × (V' → E)}
    (h : OffEq ι κ d p) : envExt ι κ d (envRes ι κ p) = p := by
  refine Prod.ext (funext fun b => ?_) (funext fun b => ?_)
  · rcases site_cases (ι := ι) (κ := κ) b with ⟨a, rfl⟩ | ⟨z, rfl⟩ | ⟨hb, -⟩
    · exact envExt_fst_ι d _ a
    · rw [envExt_fst_of _ fun a => hd a z]
      exact h.1 _ fun a => hd a z
    · rw [envExt_fst_of _ hb]
      exact h.1 b hb
  · rcases site_cases (ι := ι) (κ := κ) b with ⟨a, rfl⟩ | ⟨z, rfl⟩ | ⟨hb, hb'⟩
    · exact envExt_snd_ι d _ a
    · exact envExt_snd_κ hd d _ z
    · rw [envExt_snd_of _ hb hb']
      exact h.2 b hb hb'

end EnvConfig

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb]

section PlaceEnv

variable {V Z V' E : Type} [Fintype V] [Fintype Z] [Fintype V'] [DecidableEq V'] [DecidableEq E]

/-- **An operator on the systems `V`, their environments and the environments of the systems
`Z`, placed** on the systems `ι V` of `V'`, their environments and the environments of the
systems `κ Z` of `V'`: the identity on the registers outside `ι V` and on the environments
outside `ι V` and `κ Z`. -/
def placeEnv (ι : V ↪ V') (κ : Z ↪ V')
    (N : Matrix ((V → Lb) × ((V → E) × (Z → E))) ((V → Lb) × ((V → E) × (Z → E))) ℂ) :
    Matrix ((V' → Lb) × (V' → E)) ((V' → Lb) × (V' → E)) ℂ :=
  Matrix.of fun p q =>
    if (∀ b, (∀ a, ι a ≠ b) → p.1 b = q.1 b) ∧
        (∀ b, (∀ a, ι a ≠ b) → (∀ z, κ z ≠ b) → p.2 b = q.2 b) then
      N (p.1 ∘ ι, (p.2 ∘ ι, p.2 ∘ κ)) (q.1 ∘ ι, (q.2 ∘ ι, q.2 ∘ κ))
    else 0

omit [Fintype Lb] in
theorem placeEnv_apply (ι : V ↪ V') (κ : Z ↪ V')
    (N : Matrix ((V → Lb) × ((V → E) × (Z → E))) ((V → Lb) × ((V → E) × (Z → E))) ℂ)
    (p q : (V' → Lb) × (V' → E)) :
    placeEnv ι κ N p q =
      if (∀ b, (∀ a, ι a ≠ b) → p.1 b = q.1 b) ∧
          (∀ b, (∀ a, ι a ≠ b) → (∀ z, κ z ≠ b) → p.2 b = q.2 b) then
        N (p.1 ∘ ι, (p.2 ∘ ι, p.2 ∘ κ)) (q.1 ∘ ι, (q.2 ∘ ι, q.2 ∘ κ))
      else 0 :=
  rfl

omit [Fintype Lb] in
/-- Entries of a placed operator between configurations agreeing outside the read part. -/
private theorem placeEnv_of_offEq {ι : V ↪ V'} {κ : Z ↪ V'}
    {N : Matrix ((V → Lb) × ((V → E) × (Z → E))) ((V → Lb) × ((V → E) × (Z → E))) ℂ}
    {p q : (V' → Lb) × (V' → E)} (h : OffEq ι κ p q) :
    placeEnv ι κ N p q = N (envRes ι κ p) (envRes ι κ q) :=
  ite_eq_left h

omit [Fintype Lb] in
/-- Entries of a placed operator between configurations differing outside the read part. -/
private theorem placeEnv_of_not_offEq {ι : V ↪ V'} {κ : Z ↪ V'}
    {N : Matrix ((V → Lb) × ((V → E) × (Z → E))) ((V → Lb) × ((V → E) × (Z → E))) ℂ}
    {p q : (V' → Lb) × (V' → E)} (h : ¬ OffEq ι κ p q) : placeEnv ι κ N p q = 0 :=
  ite_eq_right h

omit [Fintype Lb] in
/-- Placement with a shared environment preserves the identity. -/
theorem placeEnv_one (ι : V ↪ V') (κ : Z ↪ V') :
    placeEnv ι κ (1 : Matrix ((V → Lb) × ((V → E) × (Z → E))) _ ℂ) = 1 := by
  ext p q
  by_cases hpq : OffEq ι κ p q
  · rw [placeEnv_of_offEq hpq, Matrix.one_apply, Matrix.one_apply]
    refine if_congr ⟨fun h => ?_, fun h => h ▸ rfl⟩ rfl rfl
    simp only [envRes, Prod.mk.injEq] at h
    refine Prod.ext (funext fun b => ?_) (funext fun b => ?_)
    · by_cases hb : ∃ a, ι a = b
      · obtain ⟨a, rfl⟩ := hb
        exact congrFun h.1 a
      · exact hpq.1 b fun a ha => hb ⟨a, ha⟩
    · rcases site_cases (ι := ι) (κ := κ) b with ⟨a, rfl⟩ | ⟨z, rfl⟩ | ⟨hb, hb'⟩
      · exact congrFun h.2.1 a
      · exact congrFun h.2.2 z
      · exact hpq.2 b hb hb'
  · rw [placeEnv_of_not_offEq hpq, Matrix.one_apply_ne]
    rintro rfl
    exact hpq ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

variable [DecidableEq V] [DecidableEq Z] [Fintype E]

/-- Placement with a shared environment is multiplicative, the systems `ι V` and `κ Z` being
distinct. -/
theorem placeEnv_mul (ι : V ↪ V') (κ : Z ↪ V') (h : ∀ a z, ι a ≠ κ z)
    (N N' : Matrix ((V → Lb) × ((V → E) × (Z → E))) ((V → Lb) × ((V → E) × (Z → E))) ℂ) :
    placeEnv ι κ (N * N') = placeEnv ι κ N * placeEnv ι κ N' := by
  classical
  ext p q
  rw [Matrix.mul_apply]
  by_cases hpq : OffEq ι κ p q
  · have hterm : ∀ r, placeEnv ι κ N p r * placeEnv ι κ N' r q =
        if OffEq ι κ p r then N (envRes ι κ p) (envRes ι κ r) * N' (envRes ι κ r) (envRes ι κ q)
        else 0 := by
      intro r
      by_cases hr : OffEq ι κ p r
      · rw [ite_eq_left hr, placeEnv_of_offEq hr, placeEnv_of_offEq (hr.symm.trans hpq)]
      · rw [ite_eq_right hr, placeEnv_of_not_offEq hr, zero_mul]
    rw [placeEnv_of_offEq hpq, Matrix.mul_apply, Finset.sum_congr rfl fun r _ => hterm r,
      ← Finset.sum_filter]
    refine Finset.sum_nbij' (envExt ι κ p) (envRes ι κ)
      (fun x _ => Finset.mem_filter.2 ⟨mem_univ _, offEq_envExt p x⟩) (fun _ _ => mem_univ _)
      (fun x _ => envRes_envExt h p x)
      (fun r hr => envExt_envRes h (Finset.mem_filter.1 hr).2) fun x _ => ?_
    rw [envRes_envExt h p x]
  · rw [placeEnv_of_not_offEq hpq]
    refine (Finset.sum_eq_zero fun r _ => ?_).symm
    by_cases hr : OffEq ι κ p r
    · rw [placeEnv_of_not_offEq fun hrq => hpq (hr.trans hrq), mul_zero]
    · rw [placeEnv_of_not_offEq hr, zero_mul]

end PlaceEnv

variable {A : Alphabet Lb} {W Sc Rb : Type} [Fintype W] [DecidableEq W] [Fintype Rb]
  [DecidableEq Rb] (K : Kit A W Sc Rb) [Inhabited Lb]
  {n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B] (C : ACircuit A n B M Out)
  {Y : Type} [Fintype Y] [DecidableEq Y] {φ : (Y → Lb) → ℂ} {hφ : star φ ⬝ᵥ φ = 1}
  {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F' : Finset (Fin (K.nc C + 2))}
  {blk₁ : Fin (K.nc C + 2) → Finset (B × W ⊕ Y)}

/-- The systems of the gadget of `j` among the systems of the compiled circuit with the idle
systems `Y`. -/
def gadEmb (j : Fin (n + 2)) : Fin (A.ar (C.prog.sh j)) × W ↪ B × W ⊕ Y :=
  ((C.prog.pos j).prodMap (Function.Embedding.refl W)).trans Function.Embedding.inl

/-- The systems of the block of the link `k` among the systems of the compiled circuit with
the idle systems `Y`. -/
def ecEmb (k : Layout.ULink C.blk) : W ↪ B × W ⊕ Y :=
  (⟨fun w => (k.val.2, w), Prod.mk_right_injective _⟩ : W ↪ B × W).trans
    Function.Embedding.inl

/-- The idle systems of a set `S`, among the systems of the compiled circuit with the idle
systems `Y`. -/
def idleEmb (S : Finset Y) : {y // y ∈ S} ↪ B × W ⊕ Y :=
  (Function.Embedding.subtype _).trans Function.Embedding.inr

-- SKEL unit=g14.s6_kcut size=L route=as Kit.exists_alone_gad, the environments of S kept in the cut
/-- **The gadget of `j` inside a realization of the compiled circuit with a shared environment
is the gadget alone, placed** (Gottesman, Definitions 10.2, 10.5, 14.1): if the locations of
the gadget of `j` act on their systems and on idle systems of `S`, and the realization reaches
the idle systems of `S` through their environments only, there is a realization of the gadget
of the shape of `j` alone, for the parameter selected by the memory, whose environment is that
of its systems and of the idle systems of `S`, with as many faulty locations, locations acting
on their systems, whose Kraus operators and outcomes along the gadget are those of the
realization of the compiled circuit, and whose visible outcome is that of the decoded outcome
of the gadget. -/
theorem exists_alone_gad_env {En : Finset (B × W ⊕ Y)}
    (r : ((K.compile C).cm.addEnv Y φ hφ).EnvRealization blk₁ En Eb F') (j : Fin (n + 2))
    (S : Finset Y)
    (hblk : ∀ x ∈ gadList (K.ce C) j, blk₁ x ⊆
      ((K.compile C).blk x).map Function.Embedding.inl ∪ S.map Function.Embedding.inr)
    (hS : S.map Function.Embedding.inr ⊆ En) (m : M × (B → Sc)) :
    ∃ (F : Finset (Fin (K.ng (C.prog.sh j) + 2)))
      (rs : (K.gadC (C.prog.sh j) (C.prog.sel j m.1)).ViewRealization
        ((Fin (A.ar (C.prog.sh j)) × W → Eb) × ({y // y ∈ S} → Eb)) F)
      (f : r.toViewRealization.PIdx (gadList (K.ce C) j) ≃
        rs.PIdx (List.finRange (K.ng (C.prog.sh j) + 2)))
      (ψ : ((K.compile C).cm.addEnv Y φ hφ).OPath (gadList (K.ce C) j) ≃
        (K.gadC (C.prog.sh j) (C.prog.sel j m.1)).OPath
          (List.finRange (K.ng (C.prog.sh j) + 2))),
      #F = nFaults F' (gadList (K.ce C) j) ∧
      (∀ i m' k, RegLocal (rs.op i ((K.gadC (C.prog.sh j) (C.prog.sel j m.1)).gate i m') k)
        ((K.gadAt (C.prog.sh j) (C.prog.sel j m.1)).blk i)) ∧
      (∀ pth, r.toViewRealization.pOp (gadList (K.ce C) j) m pth =
        placeEnv (gadEmb C j) (idleEmb S)
          (rs.pOp (List.finRange (K.ng (C.prog.sh j) + 2)) (fun c => m.2 (C.prog.pos j c))
            (f pth))) ∧
      (∀ pth, rs.pOut (List.finRange (K.ng (C.prog.sh j) + 2))
          (fun c => m.2 (C.prog.pos j c)) (f pth) =
        ψ (r.toViewRealization.pOut (gadList (K.ce C) j) m pth)) ∧
      ∀ o, K.fin (C.prog.sh j) ((K.gadC (C.prog.sh j) (C.prog.sel j m.1)).runMem
          (List.finRange (K.ng (C.prog.sh j) + 2)) (fun c => m.2 (C.prog.pos j c)) (ψ o)) =
        A.vis (C.prog.sh j) (K.dlab C j ((K.compile C).cm.opathOfEnv _ o)) := by
  sorry

-- SKEL unit=g14.s6_kcut size=L route=as Kit.exists_alone_ec, with ecEmb
/-- **The EC gadget of a link inside a realization of the compiled circuit with idle systems is
the EC gadget alone, placed on the block of the link**, when the locations of the EC gadget
act on their systems only: its environment is that of the systems of its block. -/
theorem exists_alone_ec_env
    (r : ((K.compile C).cm.addEnv Y φ hφ).ViewLocalRealization blk₁ Eb F')
    (k : Layout.ULink C.blk)
    (hblk : ∀ x ∈ ecList (K.ce C) k, blk₁ x ⊆ ((K.compile C).blk x).map Function.Embedding.inl)
    (m : M × (B → Sc)) :
    ∃ (F : Finset (Fin (K.ne + 2))) (rs : K.ecC.ViewRealization (W → Eb) F)
      (f : r.toViewRealization.PIdx (ecList (K.ce C) k) ≃
        rs.PIdx (List.finRange (K.ne + 2))),
      #F = nFaults F' (ecList (K.ce C) k) ∧
      (∀ i m' k', RegLocal (rs.op i (K.ecC.gate i m') k') (K.ec.blk i)) ∧
      ∀ pth, r.toViewRealization.pOp (ecList (K.ce C) k) m pth =
        place (ecEmb (Y := Y) C k)
          (rs.pOp (List.finRange (K.ne + 2)) (m.2 k.val.2) (f pth)) := by
  sorry

end Kit

end HilbertMB
