/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.UnivSupport
import FTQCLean.FT.Hamiltonian.WaitStab
import FTQCLean.FT.Tower.CoherentInputGram
import FTQCLean.FT.Tower.CoherentInputLift

/-!
# Logical Pauli frames through the scheduled tower with injection

This file covers the frame half of Lemma 15.7 (p. 312) for the scheduled tower with injection
at every level (`QHam.jlevelW`). The fault paths considered are those whose level-`0` bad set
consists of input waits of raw magic states ("leaves") only.

A binary symplectic path of a slice of the level `0` avoids these leaves and starts from a Pauli
frame of the raw register. It lifts to a path of the level `n` that avoids both fault paths, and
the decoder turns the record flip of the lifted path into the record flip of the path of the
level `0`. Consequently a monomial frame of the configurations of the level `n` carries the fault
runs from `ψ` to those from `X^{u.1} Z^{u.2} ψ`, and the decoded Gram form is covariant.

This generalizes `QIn.liftL`, `QIn.exists_frame_of_path` and `QIn.gramI_pmat` in two ways: from
the input tower to the tower with injection and wait fills, and from good fault paths with
empty bad set to bad sets of leaves.

## Main definitions

* `QHam.lvn A M F n`, `QHam.lv0 A M F`: the level `n` of the scheduled tower of the composite
  circuit on perfect `|T⟩` states, and its level `0` without fills.
* `QHam.leafW A M F`: the input waits of the raw magic states (the leaves).
* `QHam.leafBad A M F n Φ`: the raw magic qubits whose input wait is in the level-`0` bad set
  of `Φ`.
* `QHam.runW A M F n N ψ`: the fault run of the level `n` with location operators `N` from the
  raw register state `ψ`.
* `QHam.gR A M F κ' κ`: the level-`0` effect of the logical record `κ` in the slice `κ'`, pulled
  back to the raw register.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Lemma 15.7 (p. 312); Sections 13.2 and 13.4-13.5 for magic states.
-/

open Matrix Finset

namespace QHam

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower

/-! ### Paths through a program with its idle waits prepared -/

section Generic

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

/-- **The bits on a qubit pass unchanged** through a stretch of a path none of whose locations
acts on the qubit. -/
theorem spath_frame_of_forall {β h p : L → Bool} {Ψ : Finset L} {Fl : L → Bool} (z : Q) :
    ∀ (P : List (L × Op Q)) (w w' : Fr Q), SPath β h p Ψ P w w' Fl →
      (∀ x ∈ P, z ∉ opSupp x.2) → w'.1 z = w.1 z ∧ w'.2 z = w.2 z
  | [], w, w', hP, _ => by
    change w' = w at hP
    subst hP
    exact ⟨rfl, rfl⟩
  | y :: P, w, w', hP, hz => by
    rw [spath_cons_iff] at hP
    obtain ⟨w₁, hy, hr⟩ := hP
    obtain ⟨e1, e2⟩ := spath_frame_of_forall z P w₁ w' hr fun x hx =>
      hz x (List.mem_cons_of_mem _ hx)
    obtain ⟨f1, f2⟩ := lstep_frame hy z (hz y List.mem_cons_self)
    exact ⟨e1.trans f1, e2.trans f2⟩

/-- **The bits vanish on the qubit of an avoided first location**: if a path avoids the first
location on the qubit `z`, its bits at the start vanish on `z`. -/
theorem spath_zero_of_firstOn {β h p : L → Bool} {Ψ : Finset L} {Fl : L → Bool}
    {P : List (L × Op Q)} {w w' : Fr Q} (hP : SPath β h p Ψ P w w' Fl) {z : Q} {s : L}
    (hf : FirstOn z s P) (hs : s ∈ Ψ) : w.1 z = 0 ∧ w.2 z = 0 := by
  obtain ⟨P1, P2, rfl, hP1⟩ := hf
  obtain ⟨w₁, h1, h2⟩ := spath_split P1 _ w w' hP
  rw [spath_cons_iff] at h2
  obtain ⟨w₂, hy, -⟩ := h2
  simp only [LStep, hs, ↓reduceIte] at hy
  obtain ⟨e1, e2⟩ := spath_frame_of_forall z P1 w w₁ h1 fun x hx hz =>
    hP1 x hx ((mem_opSupp_iff_mem_supp _ _).mp hz)
  obtain ⟨z1, z2⟩ := hy.2.1 z (by simp [opSupp])
  rw [← e1, ← e2]
  exact ⟨z1, z2⟩

/-- **Paths through a program with its idle waits prepared** (`fixP T`): a path whose bits vanish
off `T` is, with the same flips, a path through the program in which the waits on qubits outside
`T` before their first preparation are preparations, provided every location other than an
unflagged wait acts on qubits of `S ⊆ T` or on prepared qubits. -/
theorem spath_fixP {β h p : L → Bool} {Ψ : Finset L} {Fl : L → Bool} :
    ∀ (P : List (L × Op Q)) (T : Finset Q) (S : Set Q) (w w' : Fr Q), (∀ q ∈ S, q ∈ T) →
      PrepFirstH (fun l => h l || p l) S P → (∀ q, q ∉ T → w.1 q = 0 ∧ w.2 q = 0) →
      SPath β h p Ψ P w w' Fl → SPath β h p Ψ (fixP T P) w w' Fl
  | [], _, _, _, _, _, _, _, hP => hP
  | (l, op) :: P, T, S, w, w', hST, hpf, hw, hP => by
    rw [spath_cons_iff] at hP
    obtain ⟨w₁, hy, hr⟩ := hP
    have hkeep : ∀ j, j ∉ T → (∀ q ∈ opSupp op, q ∈ T) → w₁.1 j = 0 ∧ w₁.2 j = 0 :=
      fun j hj hT => by
        obtain ⟨e1, e2⟩ := lstep_frame hy j fun h => hj (hT j h)
        rw [e1, e2]
        exact hw j hj
    cases op with
    | prep q =>
      change SPath β h p Ψ ((l, .prep q) :: fixP (insert q T) P) w w' Fl
      rw [spath_cons_iff]
      refine ⟨w₁, hy, spath_fixP P (insert q T) (insert q S) w₁ w' (fun q' hq' => ?_) hpf
        (fun j hj => ?_) hr⟩
      · rcases hq' with rfl | h'
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (hST q' h')
      · have hjq : j ∉ opSupp (Op.prep q) := fun h' => hj (by
          rw [show j = q by simpa [opSupp] using h']
          exact mem_insert_self _ _)
        obtain ⟨e1, e2⟩ := lstep_frame hy j hjq
        rw [e1, e2]
        exact hw j fun h' => hj (mem_insert_of_mem h')
    | cnot a c hac =>
      change SPath β h p Ψ ((l, .cnot a c hac) :: fixP T P) w w' Fl
      obtain ⟨ha, hc, hpf'⟩ := hpf
      rw [spath_cons_iff]
      refine ⟨w₁, hy, spath_fixP P T S w₁ w' hST hpf' (fun j hj => hkeep j hj ?_) hr⟩
      intro q hq
      rcases (by simpa [opSupp] using hq : q = a ∨ q = c) with rfl | rfl
      · exact hST q ha
      · exact hST q hc
    | meas q =>
      change SPath β h p Ψ ((l, .meas q) :: fixP T P) w w' Fl
      obtain ⟨hq, hpf'⟩ := hpf
      rw [spath_cons_iff]
      refine ⟨w₁, hy, spath_fixP P T S w₁ w' hST hpf' (fun j hj => hkeep j hj ?_) hr⟩
      intro q' hq'
      rw [show q' = q by simpa [opSupp] using hq']
      exact hST q hq
    | wait q =>
      obtain ⟨hg, hpf'⟩ := hpf
      by_cases hqT : q ∈ T
      · rw [show fixP T ((l, Op.wait q) :: P) = (l, Op.wait q) :: fixP T P by simp [fixP, hqT],
          spath_cons_iff]
        refine ⟨w₁, hy, spath_fixP P T S w₁ w' hST hpf' (fun j hj => hkeep j hj ?_) hr⟩
        intro q' hq'
        rw [show q' = q by simpa [opSupp] using hq']
        exact hqT
      · rw [show fixP T ((l, Op.wait q) :: P) = (l, Op.prep q) :: fixP (insert q T) P by
          simp [fixP, hqT], spath_cons_iff]
        have hfl : h l = false ∧ p l = false := by
          rw [← Bool.or_eq_false_iff]
          cases hgl : (h l || p l)
          · rfl
          · exact absurd (hST q (hg hgl)) hqT
        have hz : ZeroOn w (Op.prep q) := fun j hj => by
          rw [show j = q by simpa [opSupp] using hj]
          exact hw q hqT
        have hw₁ : w₁ = w ∧ Fl l = false := by
          simp only [LStep] at hy
          split_ifs at hy
          · exact ⟨hy.2.2, hy.1⟩
          · obtain ⟨ha, hw'⟩ := hy
            simp only [hfl.1, hfl.2, Bool.false_eq_true, ↓reduceIte] at hw'
            exact ⟨hw', ha⟩
        obtain ⟨rfl, hF⟩ := hw₁
        refine ⟨w₁, ?_, spath_fixP P (insert q T) S w₁ w' (fun q' h' => mem_insert_of_mem
          (hST q' h')) hpf' (fun j hj => hw j fun h' => hj (mem_insert_of_mem h')) hr⟩
        unfold LStep
        split_ifs
        · exact ⟨hF, hz, rfl⟩
        · rw [hF]
          exact sstep_of_zero _ _ _ _ w₁ hz

/-- **Preparing idle qubits keeps the register**: `fixP` changes no measurement. -/
theorem regRec_fixP (T : Finset Q) (P : List (L × Op Q)) (s : L → Bool) :
    regRec (fixP T P) s = regRec P s := by
  unfold regRec
  generalize (0 : L → Bool) = r
  induction P generalizing T r with
  | nil => rfl
  | cons x P ih =>
    obtain ⟨l, op⟩ := x
    cases op with
    | prep q => exact ih _ _
    | cnot a c hac => exact ih _ _
    | meas q => exact ih _ _
    | wait q =>
      by_cases hqT : q ∈ T
      · rw [show fixP T ((l, Op.wait q) :: P) = (l, Op.wait q) :: fixP T P by simp [fixP, hqT]]
        exact ih _ _
      · rw [show fixP T ((l, Op.wait q) :: P) = (l, Op.prep q) :: fixP (insert q T) P by
          simp [fixP, hqT]]
        exact ih _ _

/-- **Relabelled locations keep their steps**, labels on the right: a path is, with the same
flips, a path along the program with the labels `Sum.inr l`, at locations avoided only if the
original ones are. -/
theorem spath_map_inr {C : Type} [DecidableEq C] {β h p : L → Bool} (β' h' p' : C → Bool)
    {A : Finset (C ⊕ L)} {Ψ : Finset L} {Fl : L → Bool} (Fl' : C → Bool) :
    ∀ (P : List (L × Op Q)) (m m' : Fr Q),
      (∀ y ∈ P, Sum.inr y.1 ∈ A → y.1 ∈ Ψ) → SPath β h p Ψ P m m' Fl →
      SPath (Sum.elim β' β) (Sum.elim h' h) (Sum.elim p' p) A
        (P.map fun x => (Sum.inr x.1, x.2)) m m' (Sum.elim Fl' Fl)
  | [], _, _, _, h => h
  | y :: P, m, m', hA, h => by
    rw [List.map_cons, spath_cons_iff]
    rw [spath_cons_iff] at h
    obtain ⟨m₁, hy, hr⟩ := h
    refine ⟨m₁, ?_, spath_map_inr β' h' p' Fl' P m₁ m'
      (fun z hz => hA z (List.mem_cons_of_mem _ hz)) hr⟩
    simp only [LStep] at hy ⊢
    by_cases hΨ : y.1 ∈ Ψ
    · simp only [hΨ, ↓reduceIte] at hy
      obtain ⟨hF, hz, rfl⟩ := hy
      by_cases hyA : (Sum.inr y.1 : C ⊕ L) ∈ A
      · simp only [hyA, ↓reduceIte, Sum.elim_inr]
        exact ⟨hF, hz, trivial⟩
      · simp only [hyA, ↓reduceIte, Sum.elim_inr, hF]
        exact sstep_of_zero _ _ _ _ _ hz
    · have hyA : (Sum.inr y.1 : C ⊕ L) ∉ A := fun h' => hΨ (hA y List.mem_cons_self h')
      simp only [hΨ, hyA, ↓reduceIte, Sum.elim_inr] at hy ⊢
      exact hy

omit [DecidableEq Q] in
/-- **The register of a program after a prefix**, at the labels of the program, is the register
of the program. -/
theorem regRec_append_map_inr {C : Type} [DecidableEq C] (E : List (C × Op Q))
    (P : List (L × Op Q)) (s : C ⊕ L → Bool) (l : L) :
    regRec (E.map (fun x => (Sum.inl x.1, x.2)) ++ P.map fun x => (Sum.inr x.1, x.2)) s
        (Sum.inr l) = regRec P (fun l => s (Sum.inr l)) l := by
  by_cases hm : ∃ y ∈ P, y.1 = l ∧ ∃ q, y.2 = Op.meas q
  · obtain ⟨y, hy, rfl, hq⟩ := hm
    have e1 : regRec (E.map (fun x => (Sum.inl x.1, x.2)) ++ P.map fun x => (Sum.inr x.1, x.2))
        s (Sum.inr y.1) = s (Sum.inr y.1) :=
      foldl_qupd_of_exists s _ _ 0 ⟨(Sum.inr y.1, y.2),
        List.mem_append_right _ (List.mem_map_of_mem hy), rfl, hq⟩
    have e2 : regRec P (fun l => s (Sum.inr l)) y.1 = s (Sum.inr y.1) :=
      foldl_qupd_of_exists (fun l => s (Sum.inr l)) _ P 0 ⟨y, hy, rfl, hq⟩
    rw [e1, e2]
  · push Not at hm
    have e2 : regRec P (fun l => s (Sum.inr l)) l = false :=
      foldl_qupd_of_forall (fun l => s (Sum.inr l)) l P 0 hm
    have e1 : regRec (E.map (fun x => (Sum.inl x.1, x.2)) ++ P.map fun x => (Sum.inr x.1, x.2))
        s (Sum.inr l) = false := by
      refine foldl_qupd_of_forall s _ _ 0 fun x hx hxl q hq => ?_
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨c, -, rfl⟩ := List.mem_map.mp hx
        exact Sum.inl_ne_inr hxl
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact hm y hy (Sum.inr.inj hxl) q hq
    rw [e1, e2]

end Generic

/-! ### The placed register and the injection encoder -/

section Encoder

/-- **The placement of the register intertwines the Pauli operators**: `X^a Z^b` placed on the
qubits `ι` and applied after the placement is the placement after `X^a Z^b`. -/
theorem pmat_ext_mul_isoM {R Q : Type} [Fintype R] [DecidableEq R] [Fintype Q] [DecidableEq Q]
    {ι : R → Q} (hι : Function.Injective ι) (a b : R → F2) :
    pmat (ext ι a) (ext ι b) * isoM ι = isoM ι * pmat a b := by
  ext x t
  rw [pmat_mul_apply_rect, Matrix.mul_apply, Finset.sum_eq_single (t + a)]
  · rw [pmat_apply, ite_eq_left rfl]
    unfold isoM
    by_cases hx : x = ext ι (t + a)
    · have h1 : x + ext ι a = ext ι t := by
        rw [hx, ext_add hι, add_assoc, F2.vec_add_self, add_zero]
      rw [ite_eq_left h1, ite_eq_left hx, h1, dot_ext hι, ext_comp hι]
      ring
    · have h1 : x + ext ι a ≠ ext ι t := fun h =>
        hx (by rw [ext_add hι, ← h, add_assoc, F2.vec_add_self, add_zero])
      rw [ite_eq_right h1, ite_eq_right hx]
      ring
  · intro s _ hs
    rw [pmat_apply, ite_eq_right hs, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The bits after one location of the encoder, the preparations setting the bits of `t`. -/
def encStep (t : Fr (Fin 7)) (y : Fin 18 × Op (Fin 7)) (w : Fr (Fin 7)) : Fr (Fin 7) :=
  match y.2 with
  | .prep q => if MInj.encBasis y.1 then (Function.update w.1 q (t.1 q), w.2)
      else (w.1, Function.update w.2 q (t.2 q))
  | .cnot c d _ => cxz c d w
  | _ => w

/-- **Every location takes a step without flip** to the bits given by `g`. -/
def StepsOK {Q L : Type} [Fintype Q] [DecidableEq Q] (β h p : L → Bool)
    (g : L × Op Q → Fr Q → Fr Q) : List (L × Op Q) → Fr Q → Prop
  | [], _ => True
  | y :: P, w => SStep (β y.1) (h y.1) (p y.1) y.2 w (g y w) false ∧ StepsOK β h p g P (g y w)

/-- A symplectic step is decidable. -/
local instance decSStep {Q : Type} [Fintype Q] [DecidableEq Q] (β h p : Bool) (op : Op Q)
    (w w' : Fr Q) (a : Bool) : Decidable (SStep β h p op w w' a) := by
  cases op <;> unfold SStep <;> infer_instance

/-- Steps without flip are decidable. -/
local instance decStepsOK {Q L : Type} [Fintype Q] [DecidableEq Q] (β h p : L → Bool)
    (g : L × Op Q → Fr Q → Fr Q) : ∀ (P : List (L × Op Q)) (w : Fr Q),
    Decidable (StepsOK β h p g P w)
  | [], _ => isTrue trivial
  | y :: P, w => by
    unfold StepsOK
    haveI := decStepsOK β h p g P (g y w)
    infer_instance

/-- **Steps without flip make a path** avoiding no location of the program. -/
theorem spath_of_stepsOK {Q L : Type} [Fintype Q] [DecidableEq Q] [DecidableEq L]
    (β h p : L → Bool) (g : L × Op Q → Fr Q → Fr Q) (A : Finset L) :
    ∀ (P : List (L × Op Q)) (w : Fr Q), (∀ y ∈ P, y.1 ∉ A) → StepsOK β h p g P w →
      SPath β h p A P w (P.foldl (fun w y => g y w) w) fun _ => false
  | [], _, _, _ => rfl
  | y :: P, w, hA, hok => by
    rw [spath_cons_iff]
    refine ⟨g y w, ?_, spath_of_stepsOK β h p g A P (g y w)
      (fun z hz => hA z (List.mem_cons_of_mem _ hz)) hok.2⟩
    unfold LStep
    rw [ite_eq_right (hA y List.mem_cons_self)]
    exact hok.1

/-- The steps of the encoder from `X^a Z^b` on the qubit `2`. -/
theorem encSteps_ok : ∀ (c : Fin 7) (a b : F2),
    StepsOK MInj.encBasis (fun _ => false) (fun _ => false)
      (encStep (fun i => a * lw c i, fun i => b * lw c i)) encProg
      (Pi.single 2 a, Pi.single 2 b) := by
  decide

/-- The bits after the encoder from `X^a Z^b` on the qubit `2`. -/
theorem encStep_final : ∀ (c : Fin 7) (a b : F2),
    encProg.foldl (fun w y => encStep (fun i => a * lw c i, fun i => b * lw c i) y w)
      (Pi.single 2 a, Pi.single 2 b) = (fun i => a * lw c i, fun i => b * lw c i) := by
  decide

/-- **The path of the encoder**: the input `X^a Z^b` on the qubit `2` goes, without flip, to
`X^a Z^b` on the line `c` of the Fano plane. -/
theorem spath_encProg (c : Fin 7) (a b : F2) :
    SPath MInj.encBasis (fun _ => false) (fun _ => false) ∅ encProg
      (Pi.single 2 a, Pi.single 2 b) (fun i => a * lw c i, fun i => b * lw c i)
      fun _ => false := by
  have h := spath_of_stepsOK MInj.encBasis (fun _ => false) (fun _ => false)
    (encStep (fun i => a * lw c i, fun i => b * lw c i)) ∅ encProg
    (Pi.single 2 a, Pi.single 2 b) (fun _ _ => Finset.notMem_empty _) (encSteps_ok c a b)
  rwa [encStep_final] at h

/-- Every line of the Fano plane has a point. -/
theorem exists_lw_eq_one : ∀ c : Fin 7, ∃ i, lw c i = 1 := by
  decide

variable {B : Type} [DecidableEq B]

/-- The bits `w` with the block `b` replaced by the bits `v` of seven qubits. -/
def patchF (b : B) (w : Fr (B × Fin 7)) (v : Fr (Fin 7)) : Fr (B × Fin 7) :=
  (fun z => if z.1 = b then v.1 z.2 else w.1 z, fun z => if z.1 = b then v.2 z.2 else w.2 z)

/-- A `CNOT` inside the block `b` acts on the replaced bits of the block. -/
theorem patchF_cxz (b : B) (w : Fr (B × Fin 7)) (v : Fr (Fin 7)) (i j : Fin 7) :
    patchF b w (cxz i j v) = cxz (b, i) (b, j) (patchF b w v) := by
  refine Prod.ext (funext fun z => ?_) (funext fun z => ?_) <;> obtain ⟨zb, zi⟩ := z <;>
    by_cases hb : zb = b <;> simp [patchF, cxz, Function.update_apply, hb]

/-- **A step of a block in a larger register**: a step of seven qubits with no Hadamard or phase
flag is a step of the block `b`, the other bits unchanged. -/
theorem sstep_patchF (b : B) (w : Fr (B × Fin 7)) {β a : Bool} {op : Op (Fin 7)}
    {v v' : Fr (Fin 7)} (hs : SStep β false false op v v' a) :
    SStep β false false (mapOp7 b op) (patchF b w v) (patchF b w v') a := by
  have hfr : ∀ i, (∀ j, j ≠ i → v'.1 j = v.1 j ∧ v'.2 j = v.2 j) → ∀ j : B × Fin 7,
      j ≠ (b, i) → (patchF b w v').1 j = (patchF b w v).1 j ∧
        (patchF b w v').2 j = (patchF b w v).2 j := fun i h2 j hj => by
    obtain ⟨jb, ji⟩ := j
    by_cases hb : jb = b
    · subst hb
      simpa [patchF] using h2 ji fun e => hj (by rw [e])
    · simp [patchF, hb]
  cases op with
  | prep i =>
    obtain ⟨h1, h2, h3⟩ := hs
    exact ⟨by simpa [patchF] using h1, hfr i h2, by cases β <;> simpa [patchF] using h3⟩
  | meas i =>
    obtain ⟨h1, h2, h3⟩ := hs
    exact ⟨by simpa [patchF] using h1, hfr i h2, by cases β <;> simpa [patchF] using h3⟩
  | cnot i j hij =>
    obtain ⟨h1, rfl⟩ := hs
    refine ⟨h1, ?_⟩
    cases β
    · exact patchF_cxz b w v i j
    · exact patchF_cxz b w v j i
  | wait i =>
    obtain ⟨h1, rfl⟩ := hs
    exact ⟨h1, rfl⟩

/-- **The encoder of a block in a larger register**: a path of seven qubits avoiding no location
is, without flip, a path of the block `b` with the labels `(r, k)`, if no such label is to be
avoided. -/
theorem spath_patchF {R : Type} [DecidableEq R] (b : B) (r : R) (A : Finset (R × Fin 18))
    (hA : ∀ k, (r, k) ∉ A) (w : Fr (B × Fin 7)) :
    ∀ (P : List (Fin 18 × Op (Fin 7))) (v v' : Fr (Fin 7)),
      SPath MInj.encBasis (fun _ => false) (fun _ => false) ∅ P v v' (fun _ => false) →
      SPath (fun x : R × Fin 18 => MInj.encBasis x.2) (fun _ => false) (fun _ => false) A
        (P.map fun x => ((r, x.1), mapOp7 b x.2)) (patchF b w v) (patchF b w v')
        fun _ => false
  | [], v, v', h => by
    change v' = v at h
    subst h
    rfl
  | y :: P, v, v', h => by
    rw [spath_cons_iff] at h
    obtain ⟨v₁, hy, hr⟩ := h
    rw [List.map_cons, spath_cons_iff]
    refine ⟨patchF b w v₁, ?_, spath_patchF b r A hA w P v₁ v' hr⟩
    unfold LStep at hy ⊢
    rw [ite_eq_right (hA y.1)]
    rw [ite_eq_right (Finset.notMem_empty _)] at hy
    exact sstep_patchF b w hy

end Encoder

/-! ### The path of the injection prefix -/

section Epre

variable {R B : Type} [Fintype R] [DecidableEq R] [DecidableEq B]

/-- The bits `E` on the blocks of the register qubits of `X`, the bits `S` elsewhere. -/
def mixF (ι : R → B) (S E : Fr (B × Fin 7)) (X : Finset R) : Fr (B × Fin 7) :=
  (fun q => if ∃ r ∈ X, q.1 = ι r then E.1 q else S.1 q,
    fun q => if ∃ r ∈ X, q.1 = ι r then E.2 q else S.2 q)

/-- **The path of the injection prefix.** Suppose the bits before the prefix are `X^{x r} Z^{z r}`
on the input qubit `2` of every block `ι r`, and the bits after it are `X^{x r} Z^{z r}` on the
line `c r` of the block, the other bits unchanged. Then the prefix takes them, without flip,
along a path avoiding `A`, if the labels in `A` belong to blocks with the input `0`. -/
theorem spath_epre {ι : R → B} (hι : Function.Injective ι) (A : Finset (R × Fin 18))
    (x z : R → F2) (c : R → Fin 7) (S₀ E : Fr (B × Fin 7))
    (hS : ∀ r i, S₀.1 (ι r, i) = (Pi.single 2 (x r) : Fin 7 → F2) i ∧
      S₀.2 (ι r, i) = (Pi.single 2 (z r) : Fin 7 → F2) i)
    (hE : ∀ r i, E.1 (ι r, i) = x r * lw (c r) i ∧ E.2 (ι r, i) = z r * lw (c r) i)
    (hoff : ∀ q : B × Fin 7, q.1 ∉ Set.range ι → E.1 q = S₀.1 q ∧ E.2 q = S₀.2 q)
    (hA : ∀ r k, (r, k) ∈ A → x r = 0 ∧ z r = 0) :
    SPath (fun x : R × Fin 18 => MInj.encBasis x.2) (fun _ => false) (fun _ => false) A
      ((Finset.univ : Finset R).toList.flatMap (eblock ι)) S₀ E fun _ => false := by
  have hblock : ∀ (X : Finset R) (r : R), r ∉ X →
      SPath (fun x : R × Fin 18 => MInj.encBasis x.2)
        (fun _ => false) (fun _ => false) A (eblock ι r) (mixF ι S₀ E X)
        (mixF ι S₀ E (insert r X)) fun _ => false := by
    intro X r hr
    have hnot : ¬ ∃ r' ∈ X, ι r = ι r' := fun ⟨r', hr', he⟩ => hr (hι he ▸ hr')
    have hin : ∀ q : B × Fin 7, q.1 ≠ ι r →
        ((∃ r' ∈ insert r X, q.1 = ι r') ↔ ∃ r' ∈ X, q.1 = ι r') := fun q hq => by
      simp [Finset.mem_insert, or_and_right, exists_or, hq]
    have hblk : ∀ i : Fin 7, ∃ r' ∈ insert r X, ((ι r, i) : B × Fin 7).1 = ι r' :=
      fun _ => ⟨r, Finset.mem_insert_self _ _, rfl⟩
    by_cases h0 : x r = 0 ∧ z r = 0
    · have e : mixF ι S₀ E (insert r X) = mixF ι S₀ E X := by
        refine Prod.ext (funext fun q => ?_) (funext fun q => ?_) <;> obtain ⟨qb, i⟩ := q <;>
          by_cases hq : qb = ι r
        · subst hq
          simp only [mixF, ↓reduceIte, hblk i, hnot, (hE r i).1, (hS r i).1, h0.1,
            zero_mul, Pi.single_zero, Pi.zero_apply]
        · simp only [mixF, hin (qb, i) hq]
        · subst hq
          simp only [mixF, ↓reduceIte, hblk i, hnot, (hE r i).2, (hS r i).2, h0.2,
            zero_mul, Pi.single_zero, Pi.zero_apply]
        · simp only [mixF, hin (qb, i) hq]
      rw [e]
      refine spath_of_zero _ _ _ _ _ _ _ (fun y hy q hq => ?_) fun _ _ => rfl
      obtain ⟨x', -, rfl⟩ := mem_eblock hy
      have hq' : q.1 = ι r := supp_mapOp7 _ _ ((mem_opSupp_iff_mem_supp _ _).mp hq)
      obtain ⟨qb, i⟩ := q
      change qb = ι r at hq'
      subst hq'
      simp only [mixF, ↓reduceIte, hnot, (hS r i).1, (hS r i).2, h0.1, h0.2, Pi.single_zero,
        Pi.zero_apply, and_self]
    · have hrA : ∀ k, (r, k) ∉ A := fun k hk => h0 (hA r k hk)
      have h := spath_patchF (ι r) r A hrA (mixF ι S₀ E X) encProg _ _
        (spath_encProg (c r) (x r) (z r))
      have e1 : patchF (ι r) (mixF ι S₀ E X) (Pi.single 2 (x r), Pi.single 2 (z r)) =
          mixF ι S₀ E X := by
        refine Prod.ext (funext fun q => ?_) (funext fun q => ?_) <;> obtain ⟨qb, i⟩ := q <;>
          by_cases hq : qb = ι r
        · subst hq
          simp only [patchF, mixF, ↓reduceIte, hnot, (hS r i).1]
        · simp only [patchF, hq, ↓reduceIte]
        · subst hq
          simp only [patchF, mixF, ↓reduceIte, hnot, (hS r i).2]
        · simp only [patchF, hq, ↓reduceIte]
      have e2 : patchF (ι r) (mixF ι S₀ E X)
          ((fun i => x r * lw (c r) i), fun i => z r * lw (c r) i) =
          mixF ι S₀ E (insert r X) := by
        refine Prod.ext (funext fun q => ?_) (funext fun q => ?_) <;> obtain ⟨qb, i⟩ := q <;>
          by_cases hq : qb = ι r
        · subst hq
          simp only [patchF, mixF, ↓reduceIte, hblk i, (hE r i).1]
        · simp only [patchF, mixF, hq, ↓reduceIte, hin (qb, i) hq]
        · subst hq
          simp only [patchF, mixF, ↓reduceIte, hblk i, (hE r i).2]
        · simp only [patchF, mixF, hq, ↓reduceIte, hin (qb, i) hq]
      rw [e1, e2] at h
      have e3 : eblock ι r = encProg.map fun x => ((r, x.1), mapOp7 (ι r) x.2) := by
        simp [eblock, List.map_map, Function.comp_def]
      rw [e3]
      exact h
  have hlist : ∀ (l : List R) (X : Finset R), l.Nodup → (∀ r ∈ l, r ∉ X) →
      SPath (fun x : R × Fin 18 => MInj.encBasis x.2)
        (fun _ => false) (fun _ => false) A (l.flatMap (eblock ι))
        (mixF ι S₀ E X) (mixF ι S₀ E (X ∪ l.toFinset)) fun _ => false := by
    intro l
    induction l with
    | nil =>
      intro X _ _
      simp only [List.toFinset_nil, Finset.union_empty]
      exact rfl
    | cons r l ih =>
      intro X hnd hX
      rw [List.flatMap_cons]
      have h1 := hblock X r (hX r List.mem_cons_self)
      have h2 := ih (insert r X) (List.nodup_cons.mp hnd).2 fun r' hr' hm => by
        rcases Finset.mem_insert.mp hm with rfl | h
        · exact (List.nodup_cons.mp hnd).1 hr'
        · exact hX r' (List.mem_cons_of_mem _ hr') h
      rw [show X ∪ (r :: l).toFinset = insert r X ∪ l.toFinset by
        rw [List.toFinset_cons, Finset.union_insert, Finset.insert_union]]
      exact spath_append _ _ _ _ _ _ _ _ _ _ h1 h2
  have h := hlist (Finset.univ : Finset R).toList ∅ (Finset.nodup_toList _)
    fun _ _ h => Finset.notMem_empty _ h
  have e0 : mixF ι S₀ E ∅ = S₀ := by
    simp [mixF]
  have e1 : mixF ι S₀ E (∅ ∪ (Finset.univ : Finset R).toList.toFinset) = E := by
    refine Prod.ext (funext fun q => ?_) (funext fun q => ?_) <;> simp only [mixF] <;>
      split_ifs with hq
    · rfl
    · exact ((hoff q fun ⟨r, hr⟩ => hq ⟨r, by simp, hr.symm⟩).1).symm
    · rfl
    · exact ((hoff q fun ⟨r, hr⟩ => hq ⟨r, by simp, hr.symm⟩).2).symm
  rw [e0, e1] at h
  exact h

end Epre

/-! ### One level of the tower with injection -/

section Step

variable {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]

/-- **The lift of a path through one level of the tower with injection.** Let a path of the slice
`κ'` of a good level avoid `Ψ`, from the frame `X^{u.1} Z^{u.2}` of the register placed on the
register qubits. Then for any two fault paths of the next level whose bad sets lie in `Ψ`, there
is a path of the slice `κ'` of the next level avoiding both, from the frame `X^{u.1} Z^{u.2}` of
the register placed on the input qubits of the encoders, whose record flip the decoder of `FT`
turns into the record flip of the given path. -/
theorem spath_next {lv : JLevel A R} (hg : LateMagic.JGood A lv) (σ : Matrix (R → F2) (R → F2) ℂ)
    (κ' : A.C.L → Bool) {Ψ : Finset lv.B.L} {u : Fr R} {W : Fr lv.B.Q} {Fl : lv.B.L → Bool}
    (hpath : SPath ((lv.toI σ).slice κ').basis ((lv.toI σ).slice κ').had
      ((lv.toI σ).slice κ').ph Ψ lv.B.prog (ext lv.ι u.1, ext lv.ι u.2) W Fl)
    {Φ Φ' : Finset lv.next.B.L} (hΦ : jbad lv Φ ∪ jbad lv Φ' ⊆ Ψ) :
    ∃ (W' : Fr lv.next.B.Q) (F' : lv.next.B.L → Bool),
      SPath ((lv.next.toI σ).slice κ').basis ((lv.next.toI σ).slice κ').had
        ((lv.next.toI σ).slice κ').ph (Φ ∪ Φ') lv.next.B.prog
        (ext lv.next.ι u.1, ext lv.next.ι u.2) W' F' ∧
      ∀ ρ : lv.next.B.L → Bool, decRecS lv.fP (lv.hadK κ') (lv.phK κ') lv.B.basis false
          ((ρ + regRec lv.next.B.prog F') ∘ Sum.inr) =
        decRecS lv.fP (lv.hadK κ') (lv.phK κ') lv.B.basis false (ρ ∘ Sum.inr) +
          regRec lv.B.prog Fl := by
  set D := fixT ((lv.toI σ).slice κ') lv.regT with hD
  have hext : ∀ (t : R → F2) r, ext lv.ι t (lv.ι r) = t r := fun t r =>
    congrFun (ext_comp hg.inj t) r
  have hoffR : ∀ (t : R → F2) q, q ∉ lv.regT → ext lv.ι t q = 0 := fun t q hq =>
    ext_off t fun h => hq (lv.range_subset_regT h)
  have hfix : SPath D.basis D.had D.ph Ψ D.prog (ext lv.ι u.1, ext lv.ι u.2) W Fl :=
    spath_fixP lv.B.prog lv.regT (Set.range lv.ι) _ W (fun _ hq => lv.range_subset_regT hq)
      (hg.pf κ') (fun q hq => ⟨hoffR u.1 q hq, hoffR u.2 q hq⟩) hpath
  obtain ⟨cur, W₁, Fs, hs, hcw⟩ :=
    liftI D Ψ _ W Fl hfix (phiS D lv.wl Φ) (phiS D lv.wl Φ') hΦ
  have hzero : ∀ r k, (Sum.inl (r, k) : lv.next.B.L) ∈ Φ ∪ Φ' → u.1 r = 0 ∧ u.2 r = 0 := by
    intro r k hk
    obtain ⟨i, hi⟩ := exists_lw_eq_one (cur (lv.ι r))
    have hf := firstOn_ft (firstOn_fixP (lv.mem_regT r) (hg.first r)) i
    have hmem : gs D.prog (lv.wl r) (Sum.inr (false, i)) ∈
        phiS D lv.wl Φ ∪ phiS D lv.wl Φ' := by
      rcases Finset.mem_union.mp hk with h | h
      · exact Finset.mem_union_left _ (mem_phiS_of_wait (C := D) h i)
      · exact Finset.mem_union_right _ (mem_phiS_of_wait (C := D) h i)
    obtain ⟨h1, h2⟩ := spath_zero_of_firstOn hs hf hmem
    change ext lv.ι u.1 (lv.ι r) * lw (cur (lv.ι r)) i = 0 at h1
    change ext lv.ι u.2 (lv.ι r) * lw (cur (lv.ι r)) i = 0 at h2
    rw [hext, hi, mul_one] at h1 h2
    exact ⟨h1, h2⟩
  have hnι : ∀ r, lv.next.ι r = (dB D (lv.ι r), 2) := fun _ => rfl
  have hinjN : Function.Injective lv.next.ι := injQ_injective hg.inj
  have hS : ∀ r (i : Fin 7) (t : R → F2), ext lv.next.ι t (dB D (lv.ι r), i) =
      (Pi.single 2 (t r) : Fin 7 → F2) i := fun r i t => by
    by_cases hi : i = 2
    · subst hi
      rw [Pi.single_eq_same]
      change ext lv.next.ι t (lv.next.ι r) = t r
      exact congrFun (ext_comp hinjN t) r
    · rw [Pi.single_eq_of_ne hi]
      refine ext_off t fun ⟨r', hr'⟩ => hi ?_
      rw [hnι] at hr'
      exact (congrArg Prod.snd hr').symm
  obtain ⟨A₀, hA₀⟩ : ∃ A₀ : Finset (R × Fin 18),
      ∀ l, l ∈ A₀ ↔ (Sum.inl l : lv.next.B.L) ∈ Φ ∪ Φ' := by
    classical
    exact ⟨Finset.univ.filter fun l => (Sum.inl l : lv.next.B.L) ∈ Φ ∪ Φ', fun l => by simp⟩
  have hpre := spath_epre (ι := fun r => dB D (lv.ι r)) (dB_injective hg.inj) A₀ u.1 u.2
    (fun r => cur (lv.ι r)) (ext lv.next.ι u.1, ext lv.next.ι u.2)
    (encF D.prog cur (ext lv.ι u.1, ext lv.ι u.2)) (fun r i => ⟨hS r i u.1, hS r i u.2⟩)
    (fun r i => ⟨by
      change ext lv.ι u.1 (lv.ι r) * _ = _
      rw [hext], by
      change ext lv.ι u.2 (lv.ι r) * _ = _
      rw [hext]⟩)
    (fun q hq => ?_) (fun r k hk => hzero r k ((hA₀ _).mp hk))
  · have hinl := spath_map_inl (sft D).basis (sft D).had (sft D).ph (A := Φ ∪ Φ') Fs _ _ _
      (fun y _ hy => (hA₀ _).mpr hy) hpre
    have hinr := spath_map_inr (fun x : R × Fin 18 => MInj.encBasis x.2) (fun _ => false)
      (fun _ => false) (A := Φ ∪ Φ') (fun _ => false) _ _ _ (fun y _ hy => ?_) hs
    · refine ⟨W₁, Sum.elim (fun _ => false) Fs, spath_append _ _ _ _ _ _ _ _ _ _ hinl hinr,
        fun ρ => ?_⟩
      have h2 := decRecS_add (P := lv.fP) D.nodup hcw (lv.hadK κ') (lv.phK κ') lv.B.basis false
        (fun x hx hm => regRec_apply_of_notMeas _ _ _ fun z hz hzl => by
          rw [List.inj_on_of_nodup_map D.nodup hz hx hzl]
          exact hm)
        (fun l hl => absurd (D.complete l) hl) (ρ ∘ Sum.inr)
      refine (congrArg (decRecS lv.fP (lv.hadK κ') (lv.phK κ') lv.B.basis false) ?_).trans
        (h2.trans (congrArg (_ + ·) (regRec_fixP lv.regT lv.B.prog Fl)))
      funext l
      exact congrArg (ρ (Sum.inr l) + ·) (regRec_append_map_inr (injPre D lv.ι).prog
        (sft D).prog (Sum.elim (fun _ => false) Fs) l)
    · rcases Finset.mem_union.mp hy with h | h
      · exact Finset.mem_union_left _ (mem_phiS_of_inr (C := D) h)
      · exact Finset.mem_union_right _ (mem_phiS_of_inr (C := D) h)
  · obtain ⟨qb, i⟩ := q
    have hq' : (qb, i) ∉ Set.range lv.next.ι := fun ⟨r, hr⟩ => hq ⟨r, (congrArg Prod.fst hr)⟩
    have z1 : ext lv.next.ι u.1 (qb, i) = 0 := ext_off u.1 hq'
    have z2 : ext lv.next.ι u.2 (qb, i) = 0 := ext_off u.2 hq'
    rcases qb with q | b
    · have hqr : q ∉ lv.regT := fun h => by
        obtain ⟨r, hr⟩ : q ∈ Set.range lv.ι := by
          rw [← lv.coe_regT]
          exact h
        exact hq ⟨r, congrArg Sum.inl hr⟩
      exact ⟨(congrArg (· * lw (cur q) i) (hoffR u.1 q hqr)).trans ((zero_mul _).trans z1.symm),
        (congrArg (· * lw (cur q) i) (hoffR u.2 q hqr)).trans ((zero_mul _).trans z2.symm)⟩
    · exact ⟨z1.symm, z2.symm⟩

/-- **The lift of a path to a level filled with waits**: a path of the slice `κ'` of a scheduled
level avoiding `Ψ` is, with no flip at the waits, a path of the slice `κ'` of the level filled
with waits avoiding two sets of locations attributed to `Ψ`; the decoder ignores the waits. -/
theorem spath_fillW (lv : JLevel A R) {τ : lv.B.L → ℕ} (hτ : IsSched lv.B.prog τ)
    (σ : Matrix (R → F2) (R → F2) ℂ) (κ' : A.C.L → Bool) {Ψ : Finset lv.B.L}
    {w W : Fr lv.B.Q} {Fl : lv.B.L → Bool}
    (hpath : SPath ((lv.toI σ).slice κ').basis ((lv.toI σ).slice κ').had
      ((lv.toI σ).slice κ').ph Ψ lv.B.prog w W Fl)
    {Φ Φ' : Finset (lv.fillW τ).B.L}
    (hΦ : Φ.image (wattr lv.B.prog τ) ∪ Φ'.image (wattr lv.B.prog τ) ⊆ Ψ) :
    SPath (((lv.fillW τ).toI σ).slice κ').basis (((lv.fillW τ).toI σ).slice κ').had
        (((lv.fillW τ).toI σ).slice κ').ph (Φ ∪ Φ') (lv.fillW τ).B.prog w W
        (Sum.elim Fl fun _ => false) ∧
      ∀ ρ, (lv.fillW τ).roK κ' (ρ + regRec (lv.fillW τ).B.prog (Sum.elim Fl fun _ => false)) =
        lv.roK κ' ((fun l : lv.B.L => ρ (Sum.inl l)) + regRec lv.B.prog Fl) := by
  refine ⟨spath_wfill ((lv.toI σ).slice κ') τ hτ hpath (Φ ∪ Φ') ?_, fun ρ => ?_⟩
  · exact (Finset.image_union Φ Φ').subset.trans hΦ
  · exact congrArg (lv.roK κ') (funext fun l => congrArg (ρ (Sum.inl l) + ·)
      (regRec_wfill lv.B τ _ l))

/-- **The lift of a path to the next level with its waits**: a path of the slice `κ'` of a good
level avoiding `Ψ`, from the placed register frame `X^{u.1} Z^{u.2}`, lifts, for any two fault
paths of the next level filled with waits along any schedule `τ` whose bad sets lie in `Ψ`, to a
path of the slice `κ'` of that level avoiding both, from the placed register frame
`X^{u.1} Z^{u.2}`, whose record flip the decoder turns into the record flip of the given path. -/
theorem spath_nextW {lv : JLevel A R} (hg : LateMagic.JGood A lv)
    {τ : lv.next.B.L → ℕ} (hτ : IsSched lv.next.B.prog τ) (σ : Matrix (R → F2) (R → F2) ℂ)
    (κ' : A.C.L → Bool) {Ψ : Finset lv.B.L} {u : Fr R} {W : Fr lv.B.Q} {Fl : lv.B.L → Bool}
    (hpath : SPath ((lv.toI σ).slice κ').basis ((lv.toI σ).slice κ').had
      ((lv.toI σ).slice κ').ph Ψ lv.B.prog (ext lv.ι u.1, ext lv.ι u.2) W Fl)
    {Φ Φ' : Finset (lv.next.fillW τ).B.L}
    (hΦ : jbad lv (Φ.image (wattr lv.next.B.prog τ)) ∪
      jbad lv (Φ'.image (wattr lv.next.B.prog τ)) ⊆ Ψ) :
    ∃ (W' : Fr (lv.next.fillW τ).B.Q) (F' : (lv.next.fillW τ).B.L → Bool),
      SPath (((lv.next.fillW τ).toI σ).slice κ').basis (((lv.next.fillW τ).toI σ).slice κ').had
        (((lv.next.fillW τ).toI σ).slice κ').ph (Φ ∪ Φ') (lv.next.fillW τ).B.prog
        (ext (lv.next.fillW τ).ι u.1, ext (lv.next.fillW τ).ι u.2) W' F' ∧
      ∀ ρ, ∃ ρ', (lv.next.fillW τ).roK κ' (ρ + regRec (lv.next.fillW τ).B.prog F') =
          lv.roK κ' (ρ' + regRec lv.B.prog Fl) ∧ (lv.next.fillW τ).roK κ' ρ = lv.roK κ' ρ' := by
  obtain ⟨W₂, F₂, hs, hdec⟩ := spath_next hg σ κ' hpath
    (Φ := Φ.image (wattr lv.next.B.prog τ))
    (Φ' := Φ'.image (wattr lv.next.B.prog τ)) hΦ
  obtain ⟨hs', hro⟩ := spath_fillW lv.next hτ σ κ' hs (Φ := Φ) (Φ' := Φ') subset_rfl
  exact ⟨W₂, Sum.elim F₂ fun _ => false, hs', fun ρ =>
    ⟨_, (hro ρ).trans (congrArg (lv.roK κ') (hdec _)), rfl⟩⟩

/-- **The lift of a path to every level of the scheduled tower with injection**: a path of the
slice `κ'` of the level `0` avoiding `Ψ₀`, from the placed register frame `X^{u.1} Z^{u.2}`,
lifts, for any two fault paths of the level `n` whose level-`0` bad sets lie in `Ψ₀`, to a path
of the slice `κ'` of the level `n` avoiding both, from the placed register frame
`X^{u.1} Z^{u.2}`, whose record flip the decoder of the level turns into the record flip of the
given path. -/
theorem spath_jlevelW {𝓜 : Type} [SMagic 𝓜 A R] (M : 𝓜) (σ : Matrix (R → F2) (R → F2) ℂ)
    (κ' : A.C.L → Bool) {Ψ₀ : Finset (jlev0 M).B.L} {u : Fr R} {wf : Fr (jlev0 M).B.Q}
    {Fl : (jlev0 M).B.L → Bool}
    (hpath : SPath (((jlev0 M).toI σ).slice κ').basis (((jlev0 M).toI σ).slice κ').had
      (((jlev0 M).toI σ).slice κ').ph Ψ₀ (jlev0 M).B.prog
      (ext (jlev0 M).ι u.1, ext (jlev0 M).ι u.2) wf Fl) :
    ∀ (n : ℕ) (Φ Φ' : Finset (jlevelW M n).B.L), jbadToW M n Φ ∪ jbadToW M n Φ' ⊆ Ψ₀ →
      ∃ (W' : Fr (jlevelW M n).B.Q) (F' : (jlevelW M n).B.L → Bool),
        SPath (((jlevelW M n).toI σ).slice κ').basis (((jlevelW M n).toI σ).slice κ').had
          (((jlevelW M n).toI σ).slice κ').ph (Φ ∪ Φ') (jlevelW M n).B.prog
          (ext (jlevelW M n).ι u.1, ext (jlevelW M n).ι u.2) W' F' ∧
        ∀ ρ, (jlevelW M n).roK κ' (ρ + regRec (jlevelW M n).B.prog F') =
          (jlevelW M n).roK κ' ρ + (regRec (jlev0 M).B.prog Fl : A.C.L → Bool)
  | 0, Φ, Φ', hΦ => by
    obtain ⟨h, hro⟩ := spath_fillW (jlev0 M) (isSched_jtime0 M) σ κ' hpath
      (Φ := Φ) (Φ' := Φ') hΦ
    exact ⟨_, _, h, hro⟩
  | n + 1, Φ, Φ', hΦ => by
    obtain ⟨W, F₁, hs, hro⟩ := spath_jlevelW M σ κ' hpath n
      (jbadW (jlevelW M n) (jtimeW M n) Φ) (jbadW (jlevelW M n) (jtimeW M n) Φ') hΦ
    obtain ⟨W', F', hs', hro'⟩ := spath_nextW (SMagic.jgood_levelW M n) (isSched_injTime M n) σ κ'
      hs (Φ := Φ) (Φ' := Φ') subset_rfl
    refine ⟨W', F', hs', fun ρ => ?_⟩
    obtain ⟨ρ', h1, h2⟩ := hro' ρ
    exact h1.trans ((hro ρ').trans (congrArg (· + _) h2.symm))

end Step

namespace SMagic

variable {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R] {𝓜 : Type}
  [SMagic 𝓜 A R] (M : 𝓜)

/-- **The level `n` of the scheduled tower on perfect `|T⟩` states.** -/
noncomputable abbrev lvn (n : ℕ) : ILevel A :=
  (jlevelW M n).toI sigmaT

/-- **The level `0`** (without wait fills) on perfect `|T⟩` states: the circuit itself, whose
logical record is its record. -/
noncomputable abbrev lv0 : ILevel A :=
  (jlev0 M).toI sigmaT

/-- **The leaves**: the first locations on the raw magic qubits, their input waits. -/
noncomputable def leaves : Finset A.C.L := univ.image (jlev0 M).wl

open scoped Classical in
/-- **The bad leaves of a fault path of the level `n`**: the raw magic qubits whose input wait
belongs to the level-`0` bad set of the fault path. -/
noncomputable def leafBad (n : ℕ) (Φ : Finset (jlevelW M n).B.L) :
    Finset R :=
  univ.filter fun x => (jlev0 M).wl x ∈ jbadToW M n Φ

/-- **The fault run of the level `n`** with the location operators `N`, from the raw register
state `ψ` placed in the raw magic qubits of the level. -/
noncomputable def runW (n : ℕ)
    (N : (jlevelW M n).B.L → Bool →
      Matrix ((jlevelW M n).B.Q → F2)
        ((jlevelW M n).B.Q → F2) ℂ)
    (ψ : (R → F2) → ℂ) :
    Cfg (jlevelW M n).B.L (jlevelW M n).B.Q → ℂ :=
  QRead.runF (QRead.cfgOf (isoM (jlevelW M n).ι *ᵥ ψ))
    (jlevelW M n).B.prog N

/-- **The ideal effect of a logical record on the raw register**: the level-`0` effect
`∑_{m ↦ κ} K_mᴴ K_m` of the record `κ` in the slice `κ'`, pulled back along the placement of
the raw register. -/
noncomputable def gR (κ' κ : A.C.L → Bool) :
    Matrix (R → F2) (R → F2) ℂ :=
  (isoM (jlev0 M).ι)ᴴ *
    @id (Matrix ((jlev0 M).B.Q → F2) ((jlev0 M).B.Q → F2) ℂ)
      (gE ((lv0 M).slice κ') κ) *
    isoM (jlev0 M).ι

/-- **The lift of a leaf-avoiding path to every level of the scheduled tower** (the frame half of
Lemma 15.7). Let a binary symplectic path of the slice `κ'` of the level `0` avoid a set `Ψ₀` of
locations. Suppose it starts from the frame `X^{u.1} Z^{u.2}` of the raw register, placed in the
raw magic qubits. Then for any two fault paths of the level `n` whose level-`0` bad sets lie in
`Ψ₀`, there are:
* a frame `W₀` acting on the placed raw register as `X^{u.1} Z^{u.2}`;
* a path of the slice `κ'` of the level `n` from `W₀` that avoids both fault paths;
* the record flip `F'` of that path, which the decoder of `κ'` turns into the record flip of
  the level-`0` path. -/
theorem liftW (κ' : A.C.L → Bool) (Ψ₀ : Finset A.C.L)
    (u : Fr R) (wf : Fr A.C.Q) (Fl : A.C.L → Bool)
    (hpath : SPath ((lv0 M).slice κ').basis ((lv0 M).slice κ').had
      ((lv0 M).slice κ').ph Ψ₀ (lv0 M).B.prog
      (ext (jlev0 M).ι u.1, ext (jlev0 M).ι u.2) wf Fl)
    (n : ℕ) (Φ Φ' : Finset (jlevelW M n).B.L)
    (hΦ : jbadToW M n Φ ∪ jbadToW M n Φ' ⊆ Ψ₀) :
    ∃ (W₀ W' : Fr (jlevelW M n).B.Q)
      (F' : (jlevelW M n).B.L → Bool),
      (∀ ψ, pmat W₀.1 W₀.2 *ᵥ (isoM (jlevelW M n).ι *ᵥ ψ) =
        isoM (jlevelW M n).ι *ᵥ (pmat u.1 u.2 *ᵥ ψ)) ∧
      SPath ((lvn M n).slice κ').basis ((lvn M n).slice κ').had
        ((lvn M n).slice κ').ph (Φ ∪ Φ') (lvn M n).B.prog W₀ W' F' ∧
      ∀ ρ, (lvn M n).roK κ' (ρ + regRec (lvn M n).B.prog F') =
        (lvn M n).roK κ' ρ +
          (regRec (lv0 M).B.prog Fl : A.C.L → Bool) := by
  obtain ⟨W', F', hs, hro⟩ := spath_jlevelW M sigmaT κ' hpath n Φ Φ' hΦ
  refine ⟨(ext (jlevelW M n).ι u.1, ext (jlevelW M n).ι u.2),
    W', F', fun ψ => ?_, hs, hro⟩
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    pmat_ext_mul_isoM (SMagic.jgood_levelW M n).inj]

/-- **A logical Pauli frame through the level `n`.** For a leaf-avoiding path of the slice `κ'`
of the level `0` from the raw frame `u`, and two fault paths whose level-`0` bad sets lie in the
avoided set, one monomial symmetry of the configurations of the level `n` does both of:
* it shifts the decoded record by the record flip of the path;
* it maps the fault runs on both paths from `ψ` to those from `X^{u.1} Z^{u.2} ψ`. -/
theorem exists_frame_jlevelW (κ' : A.C.L → Bool) {Ψ₀ : Finset A.C.L}
    {u : Fr R} {wf : Fr A.C.Q} {Fl : A.C.L → Bool}
    (hpath : SPath ((lv0 M).slice κ').basis ((lv0 M).slice κ').had
      ((lv0 M).slice κ').ph Ψ₀ (lv0 M).B.prog
      (ext (jlev0 M).ι u.1, ext (jlev0 M).ι u.2) wf Fl)
    (n : ℕ) {Φ Φ' : Finset (jlevelW M n).B.L}
    (hΦ : jbadToW M n Φ ∪ jbadToW M n Φ' ⊆ Ψ₀)
    {N N' : (jlevelW M n).B.L → Bool →
      Matrix ((jlevelW M n).B.Q → F2)
        ((jlevelW M n).B.Q → F2) ℂ}
    (hN : N ∈ Frames ((lvn M n).slice κ') Φ)
    (hN' : N' ∈ Frames ((lvn M n).slice κ') Φ') :
    ∃ V : PFrame (jlevelW M n).B.L (jlevelW M n).B.Q,
      (∀ l b, star (V.cph l b) * V.cph l b = 1) ∧
      (∀ p, readQ ((lvn M n).slice κ') (V.shiftE p) =
        readQ ((lvn M n).slice κ') p +
          (regRec (lv0 M).B.prog Fl : A.C.L → Bool)) ∧
      (∀ ψ, runW M n N (pmat u.1 u.2 *ᵥ ψ) = V.act (runW M n N ψ)) ∧
      ∀ ψ, runW M n N' (pmat u.1 u.2 *ᵥ ψ) = V.act (runW M n N' ψ) := by
  obtain ⟨W₀, W', F', hlog, hs, hdec⟩ := liftW M κ' Ψ₀ u wf Fl hpath n Φ Φ' hΦ
  set D := (lvn M n).slice κ'
  let U : PFrame D.L D.Q := ⟨0, fun _ _ => 1, ⟨W₀.1, W₀.2, 0⟩⟩
  obtain ⟨V, hV, -, -, hfl⟩ := exists_achain_of_spath D D.prog U W' F' D.nodup
    (fun _ _ => ⟨rfl, rfl⟩) hs
  have hsub : ∀ x ∈ D.prog, x ∈ D.prog := fun _ h => h
  have hcph : ∀ l b, star (V.cph l b) * V.cph l b = 1 :=
    chain_cph_unit (chain_of_achain _ (idealM_mem_frames _ ∅) (empty_subset _) hV hsub)
      fun _ _ => by simp [U]
  have hrun : ∀ {Ψ : Finset D.L} {N : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ},
      N ∈ Frames D Ψ → Ψ ⊆ Φ ∪ Φ' →
        ∀ ψ, runW M n N (pmat u.1 u.2 *ᵥ ψ) = V.act (runW M n N ψ) := by
    intro Ψ N hN hΨ ψ
    have h := foldl_slotC_act N _ U V (QRead.cfgOf (isoM (jlevelW M n).ι *ᵥ ψ))
      (chain_of_achain D hN hΨ hV hsub)
    rw [act_cfgOf' U rfl fun _ _ => rfl] at h
    unfold runW QRead.runF
    rw [← hlog ψ]
    exact h
  refine ⟨V, hcph, fun p => ?_, hrun hN subset_union_left, hrun hN' subset_union_right⟩
  have key : ∀ s : D.L → Bool, (lvn M n).roK κ' (regRec D.prog (s + V.flip)) =
      (lvn M n).roK κ' (regRec D.prog s) +
        (regRec (lv0 M).B.prog Fl : A.C.L → Bool) := fun s => by
    have e : regRec D.prog V.flip = regRec D.prog F' := regRec_congr _ fun y hy => hfl y hy
    rw [regRec_add, e]
    exact hdec _
  exact key p.1

/-- **Logical Pauli covariance of the decoded Gram form at the level `n`.** For a leaf-avoiding
path from the raw frame `u` with record flip `t`, the decoded Gram form at `κ` of the runs from
`X^{u.1} Z^{u.2} ψ` and `X^{u.1} Z^{u.2} φ` equals the decoded Gram form at `κ + t` of the runs
from `ψ` and `φ`. -/
theorem gramW_pmat (κ' : A.C.L → Bool) {Ψ₀ : Finset A.C.L}
    {u : Fr R} {wf : Fr A.C.Q} {Fl : A.C.L → Bool}
    (hpath : SPath ((lv0 M).slice κ').basis ((lv0 M).slice κ').had
      ((lv0 M).slice κ').ph Ψ₀ (lv0 M).B.prog
      (ext (jlev0 M).ι u.1, ext (jlev0 M).ι u.2) wf Fl)
    (n : ℕ) {Φ Φ' : Finset (jlevelW M n).B.L}
    (hΦ : jbadToW M n Φ ∪ jbadToW M n Φ' ⊆ Ψ₀)
    {N N' : (jlevelW M n).B.L → Bool →
      Matrix ((jlevelW M n).B.Q → F2)
        ((jlevelW M n).B.Q → F2) ℂ}
    (hN : N ∈ Frames ((lvn M n).slice κ') Φ)
    (hN' : N' ∈ Frames ((lvn M n).slice κ') Φ')
    (ψ φ : (R → F2) → ℂ) (κ : A.C.L → Bool) :
    gramQ (readQ ((lvn M n).slice κ')) (runW M n N (pmat u.1 u.2 *ᵥ ψ))
        (runW M n N' (pmat u.1 u.2 *ᵥ φ)) κ =
      gramQ (readQ ((lvn M n).slice κ')) (runW M n N ψ) (runW M n N' φ)
        (κ + (regRec (lv0 M).B.prog Fl : A.C.L → Bool)) := by
  obtain ⟨V, hc, hsh, h1, h2⟩ := exists_frame_jlevelW M κ' hpath n hΦ hN hN'
  rw [h1, h2, PFrame.act_eq_mono, PFrame.act_eq_mono]
  exact gramQ_symm _ V.shiftE V.mono (PFrame.star_mul_self_mono hc) _ hsh _ _ κ

end SMagic

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MagicIn A Rm)
  (F : Fac)

/-- **The level `n` of the scheduled tower of the composite circuit on perfect `|T⟩` states.** -/
noncomputable abbrev lvn (n : ℕ) : ILevel (compW A M F) := SMagic.lvn (compMagic A M F) n

/-- **The level `0` of the composite circuit** (without wait fills) on perfect `|T⟩` states. -/
noncomputable abbrev lv0 : ILevel (compW A M F) := SMagic.lv0 (compMagic A M F)

/-- **The input waits of the raw magic states** among the locations of the composite circuit. -/
noncomputable abbrev leafW : Finset (compW A M F).C.L := SMagic.leaves (compMagic A M F)

/-- **The bad leaves of a fault path of the level `n`** of the composite circuit. -/
noncomputable abbrev leafBad (n : ℕ) (Φ : Finset (jlevelW (compMagic A M F) n).B.L) :
    Finset (Rm × F.Lv) := SMagic.leafBad (compMagic A M F) n Φ

/-- **The fault run of the level `n`** of the composite circuit from the raw register state. -/
noncomputable abbrev runW (n : ℕ)
    (N : (jlevelW (compMagic A M F) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F) n).B.Q → F2)
        ((jlevelW (compMagic A M F) n).B.Q → F2) ℂ)
    (ψ : (Rm × F.Lv → F2) → ℂ) :
    Cfg (jlevelW (compMagic A M F) n).B.L (jlevelW (compMagic A M F) n).B.Q → ℂ :=
  SMagic.runW (compMagic A M F) n N ψ

/-- **The ideal effect of a logical record of the composite circuit on the raw register.** -/
noncomputable abbrev gR (κ' κ : (compW A M F).C.L → Bool) :
    Matrix (Rm × F.Lv → F2) (Rm × F.Lv → F2) ℂ := SMagic.gR (compMagic A M F) κ' κ

end QHam
