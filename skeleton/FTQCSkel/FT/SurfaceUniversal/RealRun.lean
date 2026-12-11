/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.SurfaceUniversal.RealGadget

/-!
# The run of a program by gadgets is a realization

Given one `Gadget` for every instruction of a program, `Realization.ofGadgets` is the noisy
run of the program: the coordinate of step `t` carries a set of faulty slots and either the
mark that the step was skipped or a record of one of the gadgets; the operator of step `t` is
the identity on the skipped mark when the guard fails, the operator of the gadget of `t` on its
own records when the guard holds, and zero otherwise. Completeness, causality, the scalars and
their unbiasedness, and the law of every step follow from the fields of the gadgets, and the
event that a step is not good is witnessed by fault sets among the slots of its gadget.

`surface_threshold_gadgets` is the threshold statement of Section 17.3.5 for the run of the
compiled program of a word by any gadgets of the instructions: no realization is assumed.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
Section 17.3.5 (eq. (17.13)) and Theorem 10.4.
-/

open Finset Matrix

namespace SurfaceComputation

variable {κ : Type} [Fintype κ] [DecidableEq κ] {V : Type} [Fintype V] [DecidableEq V]
  {enc : ((κ → F2) → ℂ) →ₗ[ℂ] (V → ℂ)} {p β : ℝ} {P : List (GInstr κ)}

/-- The fault locations of the run of a program by gadgets: the slots of the gadgets of all
steps. -/
abbrev RunLoc (G : ∀ t : Fin P.length, Gadget enc (P.get t).instr.kraus p β) : Type :=
  Σ t : Fin P.length, (G t).Slot

/-- The coordinate of a step of the run: a set of faulty locations and either the mark `none`
of a skipped step or a record of the gadget of some step. -/
abbrev RunCoord (G : ∀ t : Fin P.length, Gadget enc (P.get t).instr.kraus p β) : Type :=
  Finset (RunLoc G) × Option (Σ t : Fin P.length, (G t).Rec)

namespace Run

variable (G : ∀ t : Fin P.length, Gadget enc (P.get t).instr.kraus p β)

/-- The recorded bit of a coordinate: that of its record, and `0` for a skipped step. -/
def bit (θ : RunCoord G) : F2 := θ.2.elim 0 fun x => (G x.fst).bit x.snd

/-- The slots of the gadget of step `t` among a set of faulty locations. -/
def slots (t : Fin P.length) (F : Finset (RunLoc G)) : Finset (G t).Slot :=
  univ.filter fun s => (⟨t, s⟩ : RunLoc G) ∈ F

/-- Whether the guard of step `t` holds on the bits recorded before `t`. -/
def guard (t : Fin P.length) (ω : Fin P.length → RunCoord G) : Bool :=
  (P.get t).guard (pastRec t fun s => bit G (ω s))

/-- The fault path of a run: the location `(t, s)` is faulty if it is in the fault set of the
coordinate of step `t`. -/
def path (ω : Fin P.length → RunCoord G) : Finset (RunLoc G) :=
  univ.filter fun l => l ∈ (ω l.fst).1

/-- **The operator of step `t` of the run.** On the mark of a skipped step: the identity if the
guard fails and zero if it holds. On a record of the gadget of step `t` when the guard holds:
the operator of that gadget for the faulty slots of step `t`. Zero otherwise. -/
def A (t : Fin P.length) (ω : Fin P.length → RunCoord G) : Matrix V V ℂ :=
  (ω t).2.elim (if guard G t ω then 0 else 1) fun x =>
    if x.fst = t ∧ guard G t ω = true then (G x.fst).op (slots G x.fst (ω t).1) x.snd else 0

/-- Step `t` is good on a run unless it is executed and its gadget fails. -/
def Good (t : Fin P.length) (ω : Fin P.length → RunCoord G) : Prop :=
  ∀ x, (ω t).2 = some x → x.fst = t → guard G t ω = true →
    ¬ (G x.fst).fails (slots G x.fst (ω t).1, x.snd)

/-- The scalar of step `t` of the run: one on a rightly skipped step, the scalar of the gadget
on an executed step, zero otherwise. -/
noncomputable def c (t : Fin P.length) (ω : Fin P.length → RunCoord G) : ℂ :=
  (ω t).2.elim (if guard G t ω then 0 else 1) fun x =>
    if x.fst = t ∧ guard G t ω = true then (G x.fst).scalar (slots G x.fst (ω t).1) x.snd
    else 0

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
    A G t (Function.update ω t θ) = θ.2.elim (if guard G t ω then 0 else 1) fun x =>
      if x.fst = t ∧ guard G t ω = true then (G x.fst).op (slots G x.fst θ.1) x.snd else 0 := by
  rw [A, guard_update, Function.update_self]

/-- The scalar of step `t` after changing the coordinate of step `t` to `θ`. -/
theorem c_update (t : Fin P.length) (ω : Fin P.length → RunCoord G) (θ : RunCoord G) :
    c G t (Function.update ω t θ) = θ.2.elim (if guard G t ω then 0 else 1) fun x =>
      if x.fst = t ∧ guard G t ω = true then (G x.fst).scalar (slots G x.fst θ.1) x.snd
      else 0 := by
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
  rw [Fintype.sum_filter_fst_eq, Fintype.sum_option, Fintype.sum_sigma]
  simp only [A_update, Option.elim]
  cases guard G t ω
  · simp
  · rw [Finset.sum_eq_single t (fun s _ hs => by simp [hs]) (by simp)]
    simpa using (G t).complete (slots G t f) ψ

/-- The scalar and the good event of a step depend on the coordinates up to its own only. -/
theorem c_causal (t : Fin P.length) (ω ω' : Fin P.length → RunCoord G)
    (h : ∀ s ≤ t, ω s = ω' s) : c G t ω = c G t ω' ∧ (Good G t ω ↔ Good G t ω') := by
  unfold c Good
  rw [h t le_rfl, guard_congr G t fun s hs => h s hs.le]
  exact ⟨rfl, Iff.rfl⟩

/-- On a run whose guard of step `t` holds and whose coordinate of `t` is a record of the
gadget of `t`, step `t` is good exactly when that gadget does not fail. -/
theorem good_update_some_self (t : Fin P.length) (ω : Fin P.length → RunCoord G)
    (hg : guard G t ω = true) (F : Finset (RunLoc G)) (r : (G t).Rec) :
    Good G t (Function.update ω t (F, some ⟨t, r⟩)) ↔ ¬ (G t).fails (slots G t F, r) := by
  rw [Good, guard_update, Function.update_self]
  refine ⟨fun h => h ⟨t, r⟩ rfl rfl hg, fun h x hx _ _ => ?_⟩
  cases Option.some.inj hx
  exact h

open Classical in
/-- The scalars of a step are unbiased. -/
theorem c_unbiased (henc : ∀ φ, vecNormSq (enc φ) = vecNormSq φ) (t : Fin P.length)
    (ω : Fin P.length → RunCoord G) (f : Finset (RunLoc G)) (l : F2) :
    ∑ θ : RunCoord G with θ.1 = f ∧ bit G θ = l ∧ Good G t (Function.update ω t θ),
      Complex.normSq (c G t (Function.update ω t θ)) ≤ 1 := by
  rw [← Finset.filter_filter, Finset.sum_filter, Fintype.sum_filter_fst_eq,
    Fintype.sum_option, Fintype.sum_sigma]
  simp only [c_update, Option.elim]
  cases hg : guard G t ω
  · simp only [Bool.false_eq_true, ↓reduceIte, and_false, map_zero, ite_self,
      Finset.sum_const_zero, add_zero]
    split_ifs <;> simp
  · rw [Finset.sum_eq_single t (fun s _ hs => by simp [hs]) (by simp)]
    simp only [↓reduceIte, map_zero, ite_self, zero_add, and_true]
    have h := (G t).sum_normSq_scalar_le henc
      (fun b => LInstr.kraus_eq_zero_or_unit _ b) (slots G t f) l
    rw [Finset.sum_filter] at h
    refine le_of_eq_of_le (Finset.sum_congr rfl fun r _ => ?_) h
    simp only [bit, Option.elim, good_update_some_self G t ω hg]

/-- **The law of a step of the run**: on a good run it acts on encoded states as its scalar
times the encoded operator of the program for the recorded bits. -/
theorem A_law (t : Fin P.length) (ω : Fin P.length → RunCoord G) (h : Good G t ω)
    (φ : (κ → F2) → ℂ) :
    A G t ω *ᵥ enc φ = c G t ω • enc (progOp P t (fun s => bit G (ω s)) *ᵥ φ) := by
  have hop : progOp P t (fun s => bit G (ω s)) = if guard G t ω then
      (P.get t).instr.kraus (bit G (ω t)) else (LInstr.skip : LInstr κ).kraus (bit G (ω t)) :=
    rfl
  rw [hop]
  unfold A c Good at *
  rcases hω : ω t with ⟨F, _ | ⟨s, r⟩⟩ <;> simp only [hω] at h ⊢
  · cases guard G t ω <;> simp [bit, LInstr.kraus]
  · by_cases hs : s = t ∧ guard G t ω = true
    · obtain ⟨rfl, hg⟩ := hs
      simp only [hg, and_self, ↓reduceIte, bit, Option.elim]
      exact (G s).scalar_spec _ r (h ⟨s, r⟩ rfl rfl hg) φ
    · simp [hs]

/-- **The event that step `t` is not good is witnessed** by sets of faulty slots of the gadget
of `t`, with the weight of that gadget. -/
theorem witnessed_not_good (t : Fin P.length) :
    Witnessed (path G) (fun _ => p) (univ.map ⟨Sigma.mk t, sigma_mk_injective⟩)
      (fun ω => ¬ Good G t ω) β := by
  obtain ⟨F, -, hw, he⟩ := (G t).witnessed
  let e : (G t).Slot ↪ RunLoc G := Function.Embedding.sigmaMk (β := fun s => (G s).Slot) t
  refine ⟨F.map ⟨Finset.map e, Finset.map_injective e⟩, fun f hf => ?_, fun ω hω => ?_,
    ?_⟩
  · obtain ⟨f, -, rfl⟩ := Finset.mem_map.mp hf
    exact Finset.map_subset_map.mpr (Finset.subset_univ f)
  · simp only [Good, not_forall] at hω
    obtain ⟨⟨s, r⟩, hx, hs, hg, hf⟩ := hω
    obtain rfl : s = t := hs
    obtain ⟨f, hfF, hfs⟩ := hw (slots G s (ω s).1, r) (not_not.mp hf)
    refine ⟨f.map e, Finset.mem_map_of_mem _ hfF, fun l hl => ?_⟩
    obtain ⟨l, hlf, rfl⟩ := Finset.mem_map.mp hl
    simpa [path, slots, e] using hfs hlf
  · simpa [BadFamily.enumerator, e] using he

end Run

/-- **The run of a program by gadgets**, one for every instruction, as a realization: no
hypothesis beyond the fields of the gadgets and the norm preservation of the encoding. -/
noncomputable def Realization.ofGadgets (henc : ∀ φ, vecNormSq (enc φ) = vecNormSq φ)
    (G : ∀ t : Fin P.length, Gadget enc (P.get t).instr.kraus p β) :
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

open Classical in
/-- **The threshold for surface-code computation, for the run of a word by gadgets**
(Section 17.3.5, in the form of Theorem 10.4). Below the threshold there are constants `a`,
`b` such that for every size `N` and every `ε` a distance `d` and a factory level `r` with
`d, 3 ^ r ≤ a log (N / ε) + b` suffice: for every word `gl` with `6 |gl| + 2 |ι| ≤ N`, every
norm-preserving encoding and every choice of gadgets for the instructions of the compiled
program, each failing only on fault sets witnessed with the bound of `cG` operations at
distance `d` and one factory of level `r`, under every local stochastic noise of strength `p`
on the slots of the gadgets the law of the output of the run is within `ε` in statistical
distance of the Born distribution of the circuit `gl` applied to `|0…0⟩`. -/
theorem surface_threshold_gadgets {Δ : ℕ} (hΔ : 1 ≤ Δ) {c cG cR ε₀ p : ℝ} (hc : 0 ≤ c)
    (hcG : 0 ≤ cG) (hcR : 0 ≤ cR) (hp : 0 < p) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1)
    (hε₀ : 0 < ε₀) (hq : 4 * 14865 * ε₀ ^ 2 < 1) :
    ∃ a b : ℝ, ∀ (N : ℕ) (ε : ℝ), 1 ≤ N → 0 < ε → ε ≤ 1 →
      ∃ d r : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ a * Real.log (N / ε) + b ∧
        (3 : ℝ) ^ r ≤ a * Real.log (N / ε) + b ∧
        ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (MagicRealize.RGate ι)),
          6 * gl.length + 2 * Fintype.card ι ≤ N →
          ∀ {V : Type} [Fintype V] [DecidableEq V]
            {enc : ((Option ι → F2) → ℂ) →ₗ[ℂ] (V → ℂ)}
            (henc : ∀ φ, vecNormSq (enc φ) = vecNormSq φ)
            (G : ∀ t : Fin (LogicalCompile.prog gl).length,
              Gadget enc ((LogicalCompile.prog gl).get t).instr.kraus p
                (cG * uniformBound c Δ p d +
                  factoryBound 15 3 3 ε₀ (cR * uniformBound c Δ p d) r))
            (ν : (Fin (LogicalCompile.prog gl).length → Finset (RunLoc G)) → ℝ)
            (φ : (Option ι → F2) → ℂ),
            (∀ f, 0 ≤ ν f) → ∑ f, ν f = 1 → vecNormSq φ = 1 →
            IsLocalStochastic (pathLaw (Realization.ofGadgets henc G).path
              ((Realization.ofGadgets henc G).μ ν φ)) (fun _ => p) →
            statDist ((Realization.ofGadgets henc G).outputLaw ν (LogicalCompile.outFn gl) φ)
              (CompilingBudget.born (CompilingBudget.circuitOut
                (gl.reverse.map MagicRealize.RGate.mat).prod (EuclideanSpace.single 0 1))) ≤ ε := by
  obtain ⟨a, b, h⟩ := surface_threshold_numbers hΔ hc hcG hcR hp hr hε₀ hq
  refine ⟨a, b, fun N ε hN hε hε1 => ?_⟩
  obtain ⟨d, r, hd, hda, hra, hbound⟩ := h N ε hN hε hε1
  refine ⟨d, r, hd, hda, hra,
    fun {ι} _ _ gl hgl {V} _ _ enc henc G ν φ hν hν1 hφ noise => ?_⟩
  have hborn : progLaw (LogicalCompile.prog gl) (LogicalCompile.outFn gl) φ =
      CompilingBudget.born (CompilingBudget.circuitOut
        (gl.reverse.map MagicRealize.RGate.mat).prod (EuclideanSpace.single 0 1)) :=
    funext fun x => by
      rw [LogicalCompile.progLaw_prog gl φ hφ x, LogicalCompile.wordMat, List.take_length]
      simp [CompilingBudget.born, CompilingBudget.circuitOut, Complex.normSq_eq_norm_sq]
  rw [← hborn]
  set R := Realization.ofGadgets henc G
  refine (R.statDist_le ν hν hν1 _ φ hφ).trans <| (R.prob_not_good_le hp.le
    (fun t => univ.map ⟨Sigma.mk t, sigma_mk_injective⟩) (Run.witnessed_not_good G) _
    (fun ω => mul_nonneg (hν _) (sum_nonneg fun _ _ => Complex.normSq_nonneg _)) noise).trans ?_
  have hU : 0 ≤ uniformBound c Δ p d := by
    unfold uniformBound
    exact clusterBound_nonneg (by positivity) hr
  have hF : 0 ≤ factoryBound 15 3 3 ε₀ (cR * uniformBound c Δ p d) r :=
    factoryBound_nonneg hε₀.le (mul_nonneg hcR hU) r
  have hPN : ((LogicalCompile.prog gl).length : ℝ) ≤ N := by
    rw [LogicalCompile.length_prog]
    exact_mod_cast (by omega : _ ≤ _).trans hgl
  calc ((LogicalCompile.prog gl).length : ℝ) * (cG * uniformBound c Δ p d +
        factoryBound 15 3 3 ε₀ (cR * uniformBound c Δ p d) r)
      ≤ N * (cG * uniformBound c Δ p d +
        factoryBound 15 3 3 ε₀ (cR * uniformBound c Δ p d) r) :=
        mul_le_mul_of_nonneg_right hPN (by positivity)
    _ ≤ ε := by linarith

end SurfaceComputation
