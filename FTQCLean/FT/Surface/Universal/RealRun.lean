/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Universal.RealGadget

/-!
# The run of a program by gadgets is a realization

A step of a program executes its instruction when its guard holds and does nothing otherwise.
Doing nothing is not free of noise: the qubits wait. So the run takes, for every step, one gadget
for each value of the guard: `stepInstr P (t, true)` is the instruction of step `t`, and
`stepInstr P (t, false)` is `skip`, realized by the noisy memory of the register.

Given these gadgets, `Realization.ofGadgets` is the noisy run of the program: the coordinate of
step `t` carries a set of faulty slots and a record of one of the gadgets; the operator of step `t`
is the operator of the gadget chosen by the guard on its own records, and zero on the other
records. Completeness, causality, the scalars and their unbiasedness, and the law of every step
follow from the fields of the gadgets, and the event that a step is not good is witnessed by fault
sets among the slots of its two gadgets.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
Section 17.3.5 (eq. (17.13)) and Theorem 10.4.
-/

open Finset Matrix

namespace SurfaceComputation

variable {κ : Type} [Fintype κ] [DecidableEq κ] {V : Type} [Fintype V] [DecidableEq V]
  {enc : ((κ → F2) → ℂ) →ₗ[ℂ] (V → ℂ)} {p β : ℝ} {P : List (GInstr κ)}

omit [Fintype κ] [DecidableEq κ] in
/-- **The instruction executed at a step** for the value of its guard: the instruction of the
step if the guard holds, `skip` if it fails. -/
def stepInstr (P : List (GInstr κ)) : Fin P.length × Bool → LInstr κ
  | (t, true) => (P.get t).instr
  | (_, false) => .skip

/-- The operator of a step of a program is the Kraus operator of the executed instruction. -/
theorem progOp_eq_stepInstr (t : Fin P.length) (l : Fin P.length → F2) :
    progOp P t l = (stepInstr P (t, (P.get t).guard (pastRec t l))).kraus (l t) := by
  unfold progOp
  cases (P.get t).guard (pastRec t l) <;> rfl

/-- The fault locations of the run of a program by gadgets: the slots of the gadgets of all
steps, for both values of the guard. -/
abbrev RunLoc (G : ∀ x : Fin P.length × Bool, Gadget enc (stepInstr P x).kraus p β) : Type :=
  Σ x : Fin P.length × Bool, (G x).Slot

/-- The records of a step of the run: a record of one of the gadgets. -/
abbrev RunRec (G : ∀ x : Fin P.length × Bool, Gadget enc (stepInstr P x).kraus p β) : Type :=
  Σ x : Fin P.length × Bool, (G x).Rec

/-- The coordinate of a step of the run: a set of faulty locations and a record. -/
abbrev RunCoord (G : ∀ x : Fin P.length × Bool, Gadget enc (stepInstr P x).kraus p β) : Type :=
  Finset (RunLoc G) × RunRec G

namespace Run

variable (G : ∀ x : Fin P.length × Bool, Gadget enc (stepInstr P x).kraus p β)

/-- The recorded bit of a coordinate: that of its record. -/
def bit (θ : RunCoord G) : F2 := (G θ.2.fst).bit θ.2.snd

/-- The slots of the gadget `x` among a set of faulty locations. -/
def slots (x : Fin P.length × Bool) (F : Finset (RunLoc G)) : Finset (G x).Slot :=
  univ.filter fun s => (⟨x, s⟩ : RunLoc G) ∈ F

/-- Whether the guard of step `t` holds on the bits recorded before `t`. -/
def guard (t : Fin P.length) (ω : Fin P.length → RunCoord G) : Bool :=
  (P.get t).guard (pastRec t fun s => bit G (ω s))

/-- The fault path of a run: a location of step `t` is faulty if it is in the fault set of the
coordinate of step `t`. -/
def path (ω : Fin P.length → RunCoord G) : Finset (RunLoc G) :=
  univ.filter fun l => l ∈ (ω l.fst.1).1

/-- **The operator of step `t` of the run.** On a record of the gadget of step `t` for the value
of its guard: the operator of that gadget for its faulty slots. Zero on the other records. -/
def A (t : Fin P.length) (ω : Fin P.length → RunCoord G) : Matrix V V ℂ :=
  if (ω t).2.fst = (t, guard G t ω) then
    (G (ω t).2.fst).op (slots G (ω t).2.fst (ω t).1) (ω t).2.snd else 0

/-- Step `t` is good on a run unless the gadget that it executes fails. -/
def Good (t : Fin P.length) (ω : Fin P.length → RunCoord G) : Prop :=
  (ω t).2.fst = (t, guard G t ω) →
    ¬ (G (ω t).2.fst).fails (slots G (ω t).2.fst (ω t).1, (ω t).2.snd)

/-- The scalar of step `t` of the run: the scalar of the executed gadget on its records, and zero
on the other records. -/
noncomputable def c (t : Fin P.length) (ω : Fin P.length → RunCoord G) : ℂ :=
  if (ω t).2.fst = (t, guard G t ω) then
    (G (ω t).2.fst).scalar (slots G (ω t).2.fst (ω t).1) (ω t).2.snd else 0

/-- The guard of a step reads the coordinates before it only. -/
theorem guard_congr (t : Fin P.length) {ω ω' : Fin P.length → RunCoord G}
    (h : ∀ s < t, ω s = ω' s) : guard G t ω = guard G t ω' := by
  unfold guard
  rw [pastRec_congr t fun s hs => by rw [h s hs]]

/-- Changing the coordinate of step `t` does not change the guard of step `t`. -/
theorem guard_update (t : Fin P.length) (ω : Fin P.length → RunCoord G) (θ : RunCoord G) :
    guard G t (Function.update ω t θ) = guard G t ω :=
  guard_congr G t fun _ hs => Function.update_of_ne hs.ne _ _

/-- The operator of a step depends on the coordinates up to its own only. -/
theorem A_causal (t : Fin P.length) (ω ω' : Fin P.length → RunCoord G)
    (h : ∀ s ≤ t, ω s = ω' s) : A G t ω = A G t ω' := by
  unfold A
  rw [h t le_rfl, guard_congr G t fun s hs => h s hs.le]

/-- The operator of step `t` after changing the coordinate of step `t` to `θ`. -/
theorem A_update (t : Fin P.length) (ω : Fin P.length → RunCoord G) (θ : RunCoord G) :
    A G t (Function.update ω t θ) = if θ.2.fst = (t, guard G t ω) then
      (G θ.2.fst).op (slots G θ.2.fst θ.1) θ.2.snd else 0 := by
  rw [A, guard_update, Function.update_self]

/-- The scalar of step `t` after changing the coordinate of step `t` to `θ`. -/
theorem c_update (t : Fin P.length) (ω : Fin P.length → RunCoord G) (θ : RunCoord G) :
    c G t (Function.update ω t θ) = if θ.2.fst = (t, guard G t ω) then
      (G θ.2.fst).scalar (slots G θ.2.fst θ.1) θ.2.snd else 0 := by
  rw [c, guard_update, Function.update_self]

/-- A sum over the pairs with a given first component is a sum over the second component. -/
theorem _root_.Fintype.sum_filter_fst_eq {α β M : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [AddCommMonoid M] (a : α) (g : α × β → M) :
    ∑ x : α × β with x.1 = a, g x = ∑ b, g (a, b) := by
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single a (fun a' _ h => by
    simp [h]) (by simp)]
  simp

open Classical in
/-- For every past and every fault set the operators of a step are a complete Kraus family. -/
theorem A_complete (t : Fin P.length) (ω : Fin P.length → RunCoord G)
    (f : Finset (RunLoc G)) (ψ : V → ℂ) :
    ∑ θ : RunCoord G with θ.1 = f, vecNormSq (A G t (Function.update ω t θ) *ᵥ ψ) =
      vecNormSq ψ := by
  rw [Fintype.sum_filter_fst_eq, Fintype.sum_sigma]
  simp only [A_update]
  rw [Finset.sum_eq_single (t, guard G t ω) (fun x _ hx => by simp [hx]) (by simp)]
  simpa using (G (t, guard G t ω)).complete (slots G _ f) ψ

/-- The scalar and the good event of a step depend on the coordinates up to its own only. -/
theorem c_causal (t : Fin P.length) (ω ω' : Fin P.length → RunCoord G)
    (h : ∀ s ≤ t, ω s = ω' s) : c G t ω = c G t ω' ∧ (Good G t ω ↔ Good G t ω') := by
  unfold c Good
  rw [h t le_rfl, guard_congr G t fun s hs => h s hs.le]
  exact ⟨rfl, Iff.rfl⟩

/-- On a run whose coordinate of step `t` is a record of the executed gadget, step `t` is good
exactly when that gadget does not fail. -/
theorem good_update_self (t : Fin P.length) (ω : Fin P.length → RunCoord G)
    (F : Finset (RunLoc G)) (r : (G (t, guard G t ω)).Rec) :
    Good G t (Function.update ω t (F, ⟨(t, guard G t ω), r⟩)) ↔
      ¬ (G (t, guard G t ω)).fails (slots G _ F, r) := by
  rw [Good, guard_update, Function.update_self]
  exact ⟨fun h => h rfl, fun h _ => h⟩

open Classical in
/-- The scalars of a step are unbiased. -/
theorem c_unbiased (henc : ∀ φ, vecNormSq (enc φ) = vecNormSq φ) (t : Fin P.length)
    (ω : Fin P.length → RunCoord G) (f : Finset (RunLoc G)) (l : F2) :
    ∑ θ : RunCoord G with θ.1 = f ∧ bit G θ = l ∧ Good G t (Function.update ω t θ),
      Complex.normSq (c G t (Function.update ω t θ)) ≤ 1 := by
  rw [← Finset.filter_filter, Finset.sum_filter, Fintype.sum_filter_fst_eq, Fintype.sum_sigma]
  simp only [c_update]
  rw [Finset.sum_eq_single (t, guard G t ω) (fun x _ hx => by simp [hx]) (by simp)]
  have h := (G (t, guard G t ω)).sum_normSq_scalar_le henc
    (fun b => LInstr.kraus_eq_zero_or_unit _ b) (slots G _ f) l
  rw [Finset.sum_filter] at h
  refine le_of_eq_of_le (Finset.sum_congr rfl fun r _ => ?_) h
  simp only [bit, good_update_self G t ω, ↓reduceIte]

/-- **The law of a step of the run**: on a good run it acts on encoded states as its scalar
times the encoded operator of the program for the recorded bits. -/
theorem A_law (t : Fin P.length) (ω : Fin P.length → RunCoord G) (h : Good G t ω)
    (φ : (κ → F2) → ℂ) :
    A G t ω *ᵥ enc φ = c G t ω • enc (progOp P t (fun s => bit G (ω s)) *ᵥ φ) := by
  rw [progOp_eq_stepInstr]
  change _ = _ • enc ((stepInstr P (t, guard G t ω)).kraus (bit G (ω t)) *ᵥ φ)
  unfold A c Good at *
  split_ifs with hx
  · rw [← hx]
    exact (G _).scalar_spec _ _ (h hx) φ
  · simp

/-- The event that step `t` executes the gadget of the value `b` of its guard and that gadget
fails is witnessed by sets of faulty slots of that gadget, with its weight. -/
theorem witnessed_fails (x : Fin P.length × Bool) :
    Witnessed (path G) (fun _ => p) (univ.map ⟨Sigma.mk x, sigma_mk_injective⟩)
      (fun ω => (ω x.1).2.fst = x ∧ ¬ Good G x.1 ω) β := by
  have h := (G x).witnessed.comap_exists
    (Function.Embedding.sigmaMk (β := fun x => (G x).Slot) x) (path G)
    (R := univ.map ⟨Sigma.mk x, sigma_mk_injective⟩) fun s =>
      mem_map.2 ⟨s, mem_univ s, rfl⟩
  refine h.mono subset_rfl (fun ω hω => ?_) le_rfl
  obtain ⟨hx, hω⟩ := hω
  simp only [Good, Classical.not_imp, not_not] at hω
  obtain ⟨-, hf⟩ := hω
  rcases hθ : ω x.1 with ⟨F, y, r⟩
  simp only [hθ] at hx
  subst hx
  rw [hθ] at hf
  have hs : (univ.filter fun s => Function.Embedding.sigmaMk y s ∈ path G ω) = slots G y F := by
    ext s
    simp [slots, path, hθ]
  exact ⟨r, by rw [hs]; exact hf⟩

/-- **The event that step `t` is not good is witnessed** by sets of faulty slots of the two
gadgets of `t`, with twice their weight. -/
theorem witnessed_not_good (t : Fin P.length) :
    Witnessed (path G) (fun _ => p) (univ.filter fun l => l.fst.1 = t)
      (fun ω => ¬ Good G t ω) (2 * β) := by
  classical
  have hd : Disjoint (univ.map ⟨Sigma.mk (t, true), sigma_mk_injective⟩ : Finset (RunLoc G))
      (univ.map ⟨Sigma.mk (t, false), sigma_mk_injective⟩) := by
    rw [disjoint_left]
    intro l hl hl'
    obtain ⟨a, -, rfl⟩ := mem_map.mp hl
    obtain ⟨b, -, hb⟩ := mem_map.mp hl'
    exact absurd (congrArg Sigma.fst hb) (by simp)
  refine ((witnessed_fails G (t, true)).or_of_disjoint hd (witnessed_fails G (t, false))).mono
    (fun l hl => ?_) (fun ω hω => ?_) (by rw [two_mul])
  · rcases mem_union.mp hl with hl | hl <;> obtain ⟨a, -, rfl⟩ := mem_map.mp hl <;> simp
  · have hx : (ω t).2.fst = (t, guard G t ω) := by
      by_contra hx
      exact hω fun h => absurd h hx
    cases hg : guard G t ω with
    | true => exact Or.inl ⟨hx.trans (by rw [hg]), hω⟩
    | false => exact Or.inr ⟨hx.trans (by rw [hg]), hω⟩

/-- **The event that some step is not good**, read off a common set of faulty locations of all
steps, is witnessed with weight `2 |P| β`. -/
theorem witnessed_exists_not_good {Ω : Type*} (F : Ω → Finset (RunLoc G))
    (r : Ω → Fin P.length → RunRec G) :
    Witnessed F (fun _ => p) univ (fun ω => ∃ t, ¬ Good G t fun s => (F ω, r ω s))
      (P.length * (2 * β)) := by
  classical
  obtain ⟨Fam, -, hw, he⟩ := Witnessed.biUnion_of_disjoint (path := path G)
    (ρ := fun _ => p) (E := fun t ω => ¬ Good G t ω) (b := fun _ => 2 * β) univ
    (R := fun t => univ.filter fun l => l.fst.1 = t)
    (fun t _ s _ hts => disjoint_left.mpr fun l hl hl' => hts <|
      ((mem_filter.mp hl).2).symm.trans (mem_filter.mp hl').2)
    fun t _ => witnessed_not_good G t
  refine ⟨Fam, fun _ _ => subset_univ _, fun ω ⟨t, ht⟩ => ?_, ?_⟩
  · obtain ⟨f, hf, hfp⟩ := hw (fun s => (F ω, r ω s)) ⟨t, mem_univ _, ht⟩
    exact ⟨f, hf, hfp.trans fun l hl => (mem_filter.mp hl).2⟩
  · simpa using he

/-- If the run has no word of records, then every state of the patches is zero. -/
theorem vecNormSq_eq_zero_of_isEmpty (h : IsEmpty (Fin P.length → RunRec G)) (ψ : V → ℂ) :
    vecNormSq ψ = 0 := by
  obtain ⟨⟨t⟩, hR⟩ := isEmpty_fun.1 h
  have : IsEmpty (G (t, true)).Rec := ⟨fun r => hR.false ⟨_, r⟩⟩
  rw [← (G (t, true)).complete ∅ ψ, univ_eq_empty, sum_empty]

/-- The run has a word of coordinates as soon as the patches have a nonzero state. -/
theorem nonempty_coords {ψ : V → ℂ} (hψ : vecNormSq ψ ≠ 0) :
    Nonempty (Fin P.length → RunCoord G) :=
  (not_isEmpty_iff.1 fun h => hψ (vecNormSq_eq_zero_of_isEmpty G h ψ)).map fun r t => (∅, r t)

/-- **Summed over the records of the steps, the run preserves the squared norm.** -/
theorem sum_vecNormSq_runProd (F : Finset (RunLoc G)) (ψ : V → ℂ) :
    ∑ r : Fin P.length → RunRec G,
      vecNormSq (runProd P.length (A G) (fun t => (F, r t)) *ᵥ ψ) = vecNormSq ψ := by
  classical
  rcases isEmpty_or_nonempty (Fin P.length → RunRec G) with h | ⟨⟨r₀⟩⟩
  · rw [vecNormSq_eq_zero_of_isEmpty G h ψ, univ_eq_empty, sum_empty]
  have : Nonempty (Fin P.length → RunCoord G) := ⟨fun t => (∅, r₀ t)⟩
  rw [← sum_vecNormSq_runProd_eq P.length (A G) Prod.fst (A_causal G)
    (fun t ω f ψ => by convert A_complete G t ω f ψ) (fun _ => F) ψ]
  refine sum_nbij' (fun r t => (F, r t)) (fun ω t => (ω t).2) (fun _ _ => by simp)
    (fun _ _ => mem_univ _) (fun _ _ => rfl) (fun ω hω => funext fun t => ?_) fun _ _ => rfl
  exact Prod.ext ((mem_filter.mp hω).2 t).symm rfl

/-- A step of the run preserves a subspace that the gadgets preserve. -/
theorem A_mulVec_mem {S : Submodule ℂ (V → ℂ)}
    (hG : ∀ x F r, ∀ ψ ∈ S, (G x).op F r *ᵥ ψ ∈ S) (t : Fin P.length)
    (ω : Fin P.length → RunCoord G) {ψ : V → ℂ} (hψ : ψ ∈ S) : A G t ω *ᵥ ψ ∈ S := by
  unfold A
  split_ifs
  · exact hG _ _ _ _ hψ
  · rw [zero_mulVec]
    exact S.zero_mem

end Run

/-- **The run of a program by gadgets** as a realization: no hypothesis beyond the fields of the
gadgets and the norm preservation of the encoding. -/
noncomputable def Realization.ofGadgets (henc : ∀ φ, vecNormSq (enc φ) = vecNormSq φ)
    (G : ∀ x : Fin P.length × Bool, Gadget enc (stepInstr P x).kraus p β) :
    Realization P (RunLoc G) (RunCoord G) (Finset (RunLoc G)) V where
  path := Run.path G
  flt := Prod.fst
  bit := Run.bit G
  A := Run.A G
  causal := Run.A_causal G
  complete t ω f ψ := by classical convert Run.A_complete G t ω f ψ
  enc := enc
  enc_norm := henc
  good := Run.Good G
  c := Run.c G
  causal_c := Run.c_causal G
  unbiased t ω f l := by classical convert Run.c_unbiased G henc t ω f l
  law := Run.A_law G

end SurfaceComputation
