/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.PhysEngineNames
import FTQCLean.FT.HGPSingleShotTowerLawLayered

/-!
# Faults at the initial preparations of the engine are not seen

In Gottesman's basic model (`arXiv:1310.2984v3`, §2, lines 95–125) every location may be faulty,
preparations included, and a fresh qubit enters the computation through a preparation location.
The physical program of the engine (`SingleShotBlocks.Phys.Spec.prog`) begins by preparing every
data qubit of every block once (the labels `Spec.l0`). These preparations are bookkeeping for the
preparation-before-use property of the program: the lifetime of a data qubit started by such a
preparation is touched by that preparation only (`Spec.eq_l0_of_mem_supp_progJ`), because every
block is filled by the encoding network of its pair before any other operation acts on it. The
law of the composite (`Spec.towerLawP`) puts no fault at these labels.

This file shows that arbitrary Pauli faults at these labels change nothing.

* Generic part: in a CSS circuit, faults at preparations of a set `N` of qubits on which no other
  location acts do not change the run's record (`CSSTower.run_congr_off`), the record of the
  two-bit run (`CSSInput.grecord_congr_off`), and the Born probability of every record on every
  input (`CSSInput.recDistI_congr_off`).
* For the engine with the pairs as inputs, under any bases and any order of its program, the Born
  probabilities do not depend on the faults at the labels `Spec.l0`
  (`Spec.recDistI_circJ_congr_off_l0`).
* The law of the composite in which every initial preparation carries an arbitrary Pauli fault,
  chosen from the sample (the fault set, the adversary's choices and the noisy records of the
  towers), the branch and the record of the engine (`Spec.towerLawP₀`), is `Spec.towerLawP`
  (`Spec.towerLawP₀_eq_towerLawP`); hence the same for `Spec.towerLawM` and `Spec.towerLawML`
  (`Spec.towerLawP₀_circProgJ`, `Spec.towerLawP₀_layeredJ`).

## What this does not establish

The labels `Spec.l0` are not physical preparations of code qubits of the source: they prepare
lifetimes that nothing else uses. The physical preparations of the qubits of a block are the
preparations inside the towers, which are already faulty locations of the composite. Only Pauli
faults are covered. The space count of the clock, in which the data qubits are alive from the
time step `0`, is unchanged.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, §2, lines 95–125, and
Sections 5–7.
-/

open Finset CSSTower CSSInput SingleShotCirc

/-! ### Faults at preparations of unused qubits -/

namespace CSSTower

/-- **Faults at preparations of qubits of `N`, on which nothing else acts, are not seen**: if every
location of `P` either has the same fault under `F` and `F'` and acts on no qubit of `N`, or is a
preparation of a qubit of `N`, then two runs from states with the same record and the same bits
off `N` have the same record and the same bits off `N`. -/
theorem run_congr_off {Q L : Type} [DecidableEq Q] [DecidableEq L] (β : L → Bool)
    (P : List (L × Op Q)) {F F' : L → PF} (ω : L → Bool) (N : Set Q)
    (hP : ∀ x ∈ P, (F x.1 = F' x.1 ∧ ∀ q ∈ x.2.supp, q ∉ N) ∨ ∃ q ∈ N, x.2 = .prep q)
    {s s' : PSt Q L} (hr : s.r = s'.r) (hv : ∀ q ∉ N, s.v q = s'.v q) :
    (run β P F ω s).r = (run β P F' ω s').r ∧
      ∀ q ∉ N, (run β P F ω s).v q = (run β P F' ω s').v q := by
  induction P generalizing s s' with
  | nil => exact ⟨hr, hv⟩
  | cons x P ih =>
    simp only [run_cons]
    refine ih (fun y hy => hP y (List.mem_cons_of_mem _ hy)) ?_ ?_
    · rcases hP x List.mem_cons_self with ⟨hF, hN⟩ | ⟨q, -, hq⟩
      · rw [hF]
        funext l
        by_cases hl : l = x.1
        · subst hl
          exact step_r_congr_of_supp _ _ _ _ _ (fun q hq => hv q (hN q hq)) (congrFun hr _)
        · rw [CSSLine.step_r_of_ne _ _ _ _ _ _ hl, CSSLine.step_r_of_ne _ _ _ _ _ _ hl]
          exact congrFun hr l
      · obtain ⟨l, op⟩ := x
        simp only at hq
        subst hq
        exact hr
    · intro q hq
      rcases hP x List.mem_cons_self with ⟨hF, hN⟩ | ⟨p, hp, hpx⟩
      · rw [hF]
        by_cases hm : q ∈ x.2.supp
        · exact step_v_congr_of_supp _ _ _ _ _ (fun q hq => hv q (hN q hq)) hm
        · rw [CSSLine.step_v_of_notMem _ _ _ _ _ _ hm, CSSLine.step_v_of_notMem _ _ _ _ _ _ hm]
          exact hv q hq
      · have hm : q ∉ x.2.supp := by
          rw [hpx]
          simp only [Op.supp, List.mem_singleton]
          rintro rfl
          exact hq hp
        rw [CSSLine.step_v_of_notMem _ _ _ _ _ _ hm, CSSLine.step_v_of_notMem _ _ _ _ _ _ hm]
        exact hv q hq

end CSSTower

namespace CSSInput

variable {Out : Type} (C : Circuit Out)

/-- **Faults at preparations of unused qubits do not change the record of the two-bit run**: if
every location of `C` either has the same fault under `F` and `F'` and acts on no qubit of `N`, or
is a preparation of a qubit of `N`, then the records of the two-bit runs from every point with
every tape agree. -/
theorem grecord_congr_off {F F' : C.L → Fault} (N : Set C.Q)
    (hP : ∀ x ∈ C.prog, (F x.1 = F' x.1 ∧ ∀ q ∈ x.2.supp, q ∉ N) ∨ ∃ q ∈ N, x.2 = .prep q)
    (x z : C.Q → Bool) (ω : C.L → Bool) : grecord C x z F ω = grecord C x z F' ω := by
  have h1 := (run_congr_off C.basis C.prog (F := fun l => (F l).1) (F' := fun l => (F' l).1) ω N
    (fun y hy => (hP y hy).imp_left fun h => ⟨congrArg Prod.fst h.1, h.2⟩)
    (s := ⟨x, 0⟩) (s' := ⟨x, 0⟩) rfl fun _ _ => rfl).1
  have h2 := (run_congr_off (fun l => !C.basis l) C.prog (F := fun l => (F l).2)
    (F' := fun l => (F' l).2) ω N
    (fun y hy => (hP y hy).imp_left fun h => ⟨congrArg Prod.snd h.1, h.2⟩)
    (s := ⟨z, 0⟩) (s' := ⟨z, 0⟩) rfl fun _ _ => rfl).1
  funext l
  simp only [grecord, grec, grun, h1, h2]

/-- **Faults at preparations of unused qubits do not change the Born probabilities**: under the
hypothesis of `CSSInput.grecord_congr_off`, the Born probability of every record of `C` on every
input is the same under `F` and `F'`. -/
theorem recDistI_congr_off {F F' : C.L → Fault} (N : Set C.Q)
    (hP : ∀ x ∈ C.prog, (F x.1 = F' x.1 ∧ ∀ q ∈ x.2.supp, q ∉ N) ∨ ∃ q ∈ N, x.2 = .prep q)
    (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ) (r : C.L → Bool) :
    recDistI C ρ F r = recDistI C ρ F' r := by
  rw [recDistI_eq, recDistI_eq]
  simp only [grecord_congr_off C N hP]

end CSSInput

/-! ### The initial preparations of the engine -/

namespace SingleShotBlocks.Phys.Spec

section Generic

variable {B T Nt Ni : ℕ} {Q CX CZ : Type} [Fintype Q] [DecidableEq Q]
  [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ]
  (E : Spec B T Nt Ni Q CX CZ)

/-- **The operation of `Spec.progJ` at an initial preparation** is the preparation of the
lifetime it starts. -/
theorem snd_eq_prep_of_mem_progJ {x : E.Lab × Op E.Name} (hx : x ∈ E.progJ) {iq : Fin B × Q}
    (hl : x.1 = E.l0 iq) : x.2 = .prep (.inl iq, some (E.l0 iq)) := by
  obtain ⟨iq', o, rfl⟩ := E.eq_l0_of_mem_progJ hx (hl ▸ E.not_counted_l0 iq)
  have h0 := snd_eq_of_mem_unfoldFrom_prep (List.mem_filter.1 hx).1 (n := (.inl iq', o)) rfl
  simp only [l0, Sum.inr.injEq] at hl
  subst hl
  simp only at h0
  rw [h0]

/-- **Faults at the initial preparations are not seen** (Gottesman `arXiv:1310.2984v3`, §2,
lines 95–125): under any bases `b` and any order `P` of the program, the Born probabilities of
the records of the engine with the pairs as inputs (`Spec.circJ`), on any input, do not depend on
the faults at the labels `Spec.l0`: the lifetimes these preparations start are touched by no
other operation (`Spec.eq_l0_of_mem_supp_progJ`). -/
theorem recDistI_circJ_congr_off_l0 {Out : Type} (rdo : (E.Lab → Bool) → Out)
    (P : List (E.labsJ × Op E.Name)) (hP : E.circProgJ.Perm P) (b : E.labsJ → Bool)
    (ρ : Matrix (E.Name → F2) (E.Name → F2) ℂ) {F F' : E.labsJ → Fault}
    (h : ∀ l : E.labsJ, (∀ iq, l.val ≠ E.l0 iq) → F l = F' l) (r : E.labsJ → Bool) :
    recDistI (rebase ((E.circJ rdo).withProg P hP) b) ρ F r =
      recDistI (rebase ((E.circJ rdo).withProg P hP) b) ρ F' r := by
  let N : Set E.Name := {n | ∃ iq, n = (Sum.inl iq, some (E.l0 iq))}
  refine recDistI_congr_off (rebase ((E.circJ rdo).withProg P hP) b) N (fun x hx => ?_) ρ r
  have hx' : x ∈ E.circProgJ := hP.symm.subset hx
  obtain ⟨y, hy, hxy⟩ := List.mem_pmap.1 hx'
  subst hxy
  by_cases hl : ∃ iq, y.1 = E.l0 iq
  · obtain ⟨iq, hiq⟩ := hl
    exact Or.inr ⟨_, ⟨iq, rfl⟩, E.snd_eq_prep_of_mem_progJ hy hiq⟩
  · push Not at hl
    refine Or.inl ⟨h _ hl, ?_⟩
    rintro n hn ⟨iq, rfl⟩
    exact hl iq (E.eq_l0_of_mem_supp_progJ hy hn)

end Generic

section Faults

variable {B T Nt Ni : ℕ} {Q CX CZ : Type} [Fintype Q] [DecidableEq Q]
  (E : Spec B T Nt Ni Q CX CZ)

/-- **The fault pattern with faults at the initial preparations**: `Spec.faultOf Fe a` with the
fault `g iq` at the initial preparation `Spec.l0 iq` of every data qubit `iq`. -/
def faultOf₀ (Fe : E.Cells → Fault) (a : Fin (Nt + Ni) → (Q ⊕ Q) ⊕ (Q ⊕ Q) → F2)
    (g : Fin B × Q → Fault) : E.Lab → Fault
  | .inr (.inr (.inr (.inr iq))) => g iq
  | l => E.faultOf Fe a l

/-- Off the initial preparations, `Spec.faultOf₀` is `Spec.faultOf`. -/
theorem faultOf₀_of_ne (Fe : E.Cells → Fault) (a : Fin (Nt + Ni) → (Q ⊕ Q) ⊕ (Q ⊕ Q) → F2)
    (g : Fin B × Q → Fault) {l : E.Lab} (hl : ∀ iq, l ≠ E.l0 iq) :
    E.faultOf₀ Fe a g l = E.faultOf Fe a l := by
  rcases l with l | l | l | l | iq
  · rfl
  · rfl
  · rfl
  · rfl
  · exact absurd rfl (hl iq)

end Faults

/-! ### The law of the composite with faulty initial preparations -/

open HGPSSF

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {B T Nt Ni : ℕ} (E : Spec B T Nt Ni (Qb κ ι) (κ × ι) (ι × κ))
  {Ot : Type} {N : ℕ} (Z : Fin N → FTQCLean.Tower.PairTower Ot (Qb κ ι))
  (outs : ∀ t, ((Z t).out.circ.Loc → Symp (Z t).out.circ.Q F2) → ((Z t).out.circ.Loc → F2) →
    Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ)

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The law of the composite with faulty initial preparations, for an engine program `P`**
(Gottesman `arXiv:1310.2984v3`, Theorem 1 and §§6–7; §2, lines 95–125): `Spec.towerLawP` in which
the initial preparation `Spec.l0 iq` of every data qubit carries the Pauli fault `g ω b r iq`,
chosen from the sample `ω` (the fault set, the adversary's choices and the noisy records of the
towers), the branch `b` and the record `r` of the engine. -/
noncomputable def towerLawP₀ (P : List (E.labsJ × CSSTower.Op E.Name)) (hP : E.circProgJ.Perm P)
    {β Out : Type} [Fintype β] [DecidableEq β] [DecidableEq Out]
    (ctl : β → (E.Lab → Bool) → Out) (basb : β → Fin B → Bool) (sel : (E.Lab → Bool) → β)
    (pick : β → Fin (Nt + Ni) ↪ Fin N)
    (w : Finset (ConstantOverheadJointNoise.JointLoc (towerCircs Z) E.Cells) → ℝ)
    (κN : Finset (ConstantOverheadJointNoise.JointLoc (towerCircs Z) E.Cells) →
      ConstantOverheadJointNoise.TowerRec (towerCircs Z) →
      E.Strategy × ConstantOverheadJointNoise.TowerChoice (towerCircs Z) → ℝ)
    (g : ConstantOverheadJointNoise.JointSampleOf (towerCircs Z) E.Cells E.Strategy → β →
      (E.labsJ → Bool) → Fin B × Qb κ ι → Fault) (o : Out) : ℝ :=
  ∑ ω : ConstantOverheadJointNoise.JointSampleOf (towerCircs Z) E.Cells E.Strategy,
    w ω.1.1 * κN ω.1.1 ω.2 ω.1.2 * ∑ b : β,
      (∏ t ∈ (univ.map (pick b))ᶜ,
        (outs t (ConstantOverheadJointNoise.towerFault ω.1.1 ω.1.2.2 t) (ω.2 t)).trace).re *
        ∑ r : E.labsJ → Bool,
          if sel (CSSLine.ext r + E.frameRecP Z P hP (basb b) (pick b) ω.2) = b ∧
              ctl b (CSSLine.ext r + E.frameRecP Z P hP (basb b) (pick b) ω.2) = o then
            recDistI ((rebase ((E.circJ (ctl b)).withProg P hP)) fun l =>
                (E.withFinal (basb b)).basis l.val)
              (E.towerInM Z outs (pick b) ω.1.1 ω.1.2.2 ω.2)
              (fun l => E.faultOf₀ (E.cellFault ω.1.1
                (ω.1.2.1.val (CSSLine.ext r + E.frameRecP Z P hP (basb b) (pick b) ω.2))) 0
                  (g ω b r) l.val) r
          else 0

variable {β Out : Type} [Fintype β] [DecidableEq β] [DecidableEq Out]
  (ctl : β → (E.Lab → Bool) → Out) (basb : β → Fin B → Bool) (sel : (E.Lab → Bool) → β)
  (pick : β → Fin (Nt + Ni) ↪ Fin N)
  (w : Finset (ConstantOverheadJointNoise.JointLoc (towerCircs Z) E.Cells) → ℝ)
  (κN : Finset (ConstantOverheadJointNoise.JointLoc (towerCircs Z) E.Cells) →
    ConstantOverheadJointNoise.TowerRec (towerCircs Z) →
    E.Strategy × ConstantOverheadJointNoise.TowerChoice (towerCircs Z) → ℝ)
  (g : ConstantOverheadJointNoise.JointSampleOf (towerCircs Z) E.Cells E.Strategy → β →
    (E.labsJ → Bool) → Fin B × Qb κ ι → Fault)

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **Faulty initial preparations cost nothing** (Gottesman `arXiv:1310.2984v3`, Theorem 1 and
§§6–7; §2, lines 95–125): for every order `P` of the engine program, the law of the composite in
which the initial preparations carry arbitrary Pauli faults, chosen from the sample, the branch
and the record of the engine, is the law `Spec.towerLawP` without these faults
(`Spec.recDistI_circJ_congr_off_l0`). -/
theorem towerLawP₀_eq_towerLawP (P : List (E.labsJ × CSSTower.Op E.Name))
    (hP : E.circProgJ.Perm P) :
    E.towerLawP₀ Z outs P hP ctl basb sel pick w κN g =
      E.towerLawP Z outs P hP ctl basb sel pick w κN := by
  funext o
  unfold towerLawP₀ towerLawP
  refine Finset.sum_congr rfl fun ω _ => congrArg _ (Finset.sum_congr rfl fun b _ =>
    congrArg _ (Finset.sum_congr rfl fun r _ => ?_))
  split_ifs
  · exact E.recDistI_circJ_congr_off_l0 (ctl b) P hP _ _
      (fun l hl => E.faultOf₀_of_ne _ _ _ hl) r
  · rfl

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **Faulty initial preparations in the law of the composite** (Gottesman `arXiv:1310.2984v3`,
Theorem 1 and §§6–7; §2, lines 95–125): with the program of `Spec.circJ` itself, the law with
arbitrary Pauli faults at the initial preparations is `Spec.towerLawM`. -/
theorem towerLawP₀_circProgJ :
    E.towerLawP₀ Z outs E.circProgJ (List.Perm.refl _) ctl basb sel pick w κN g =
      E.towerLawM Z outs ctl basb sel pick w κN :=
  E.towerLawP₀_eq_towerLawP Z outs ctl basb sel pick w κN g _ _

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **Faulty initial preparations in the law with the layered engine** (Gottesman
`arXiv:1310.2984v3`, l.95, Theorem 1 and §§6–7; §2, lines 95–125): with the program of the
engine sorted by the clock `Spec.clockTime P₀` (`Spec.layeredJ P₀`), the law with arbitrary Pauli
faults at the initial preparations is `Spec.towerLawML`, hence `Spec.towerLawM`. -/
theorem towerLawP₀_layeredJ (P₀ : ℕ) :
    E.towerLawP₀ Z outs (E.layeredJ P₀ fun _ => ()).prog (List.perm_insertionSort _ _).symm ctl
        basb sel pick w κN g =
      E.towerLawM Z outs ctl basb sel pick w κN :=
  (E.towerLawP₀_eq_towerLawP Z outs ctl basb sel pick w κN g _ _).trans
    (E.towerLawML_eq_towerLawM Z outs ctl basb sel pick P₀ w κN)

end SingleShotBlocks.Phys.Spec
