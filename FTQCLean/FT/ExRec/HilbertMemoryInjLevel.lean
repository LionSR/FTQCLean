/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertMemoryInjRect

/-!
# Level reduction for the tower of Steane compilations with magic-state injections

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 14.3 (Lemma 14.5,
Theorem 14.6, eq. (14.49)) and Theorem 10.4, with Section 13.5 for the injections.

Noise of rate `p` on level `l` of the tower of a circuit with injections is simulated on the
circuit itself by noise whose rate is doubly exponentially small in `l` at the ordinary
locations and at most `43 p` at the injections.

**Scope restriction:** Steane code, `t = 1`, the memory model of the Clifford chain
(block-local CP faults seeing the selected gate, noiseless classical memory), and
`C(1363, 2) p ≤ 1 / 2`.

## Main declarations

* `HilbertMB.MemTower.QSpec.exists_simI`, `cmLevelF`: one level with fragile encoder locations.
* `HilbertMB.MemTower.exists_advNoise_towerSpec`: the two rates along the tower.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

namespace CMLevelF

open HilbertStrip

variable {Out : Type} [DecidableEq Out] {n n' : ℕ} {B Lb M B' Lb' M' : Type}
  [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb] [Fintype M] [DecidableEq M]
  [Fintype B'] [DecidableEq B'] [Fintype Lb'] [DecidableEq Lb'] [Fintype M'] [DecidableEq M']
  {Lk Le Lg : Type} [Fintype Lk] [DecidableEq Lk] [Fintype Le] [DecidableEq Le] [Fintype Lg]
  [DecidableEq Lg]
  {C' : CMCircuit n' (B' → Lb') M' Out} {blk' : Fin (n' + 2) → Finset B'}
  {C : CMCircuit n (B → Lb) M Out} {Λ : Layout n B Lk} {t : ℕ}

omit [Fintype Lk] in
/-- Membership in the fragile locations of `j`. -/
theorem mem_fragPre_iff (H : CMLevelF C' blk' C Λ t Le Lg) {j : Fin (n + 2)}
    {x : Fin (n' + 2)} :
    x ∈ H.fragPre j ↔ ∃ a ∈ H.frag j, H.e x = DagExRec.Site.gad (Lg := fun _ => Lg) j a := by
  simp [fragPre]

/-- Membership in the exRec of `j`. -/
theorem mem_exRecPre_iff (H : CMLevelF C' blk' C Λ t Le Lg) {j : Fin (n + 2)}
    {x : Fin (n' + 2)} :
    x ∈ H.exRecPre j ↔ H.e x ∈ Λ.W.exRec (Le := Le) (Lg := fun _ => Lg) j fun _ => false := by
  simp [exRecPre]

end CMLevelF

namespace MemTower

open HilbertStrip MemEC BlockCode EnvSlice EnvCode PauliFrame.TInjection SteaneCh

namespace QSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} (A : QSpec Q n Out)

set_option synthInstance.maxSize 256 in
/-- **Lemma 14.5 with injections**: a realization of the compiled circuit with faults `F'` is
simulated by a realization of the circuit with faults in `badSetI F'`. -/
theorem exists_simI [DecidableEq Out] {Eb : Type} [Fintype Eb] [DecidableEq Eb] (e₀ : EM Eb)
    {F' : Finset (Fin (A.nc + 2))}
    (r : A.compile.circuit.ViewLocalRealization A.compile.blk Eb F') :
    ∃ r0 : A.circuit.ViewLocalRealization A.blk (Sb Eb) (A.badSetI F'),
      r0.toViewRealization.out = r.toViewRealization.out := by
  classical
  have hsub : ∀ j, j ∉ A.badSetI F' → j ∉ A.badSet F' := fun j hj h =>
    hj (mem_union_left _ h)
  let G : ∀ j, j ∉ A.badSetI F' → CMCircuit.GoodLoc (A.decRect e₀ r (A.procCut F')) j :=
    fun j hj => (A.rectsOKI Eb e₀ F' r j hj).choose
  have hG : ∀ j hj, (G j hj).Pf =
      (1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ (cB Eb e₀).gFilt (A.blk j) (A.sLead F' j) :=
    fun j hj => (A.rectsOKI Eb e₀ F' r j hj).choose_spec
  refine ⟨CMCircuit.simView (A.decRect e₀ r (A.procCut F')) (A.badSetI F') G (env0 r.env)
    (env0_psd r.env_psd) (env0_trace r.env_trace), ?_⟩
  funext o
  rw [CMCircuit.simView_out (A.decRect e₀ r (A.procCut F')) (A.badSetI F') G rfl
    (fun j hj d => by
      rw [hG j hj]
      exact gFilt_mul_eq _ _ _ _ fun b hb => A.leadInv Eb e₀ F' r j (hsub j hj) b hb d) o,
    A.out_eq_decRect e₀ r (A.procCut F') o]
  rfl

/-- One level of the tower with the encoder locations of the injections fragile. -/
noncomputable def cmLevelF [Nonempty Q] [Fintype Out] [DecidableEq Out] :
    CMLevelF A.compile.circuit A.compile.blk A.circuit A.layout 1 (Fin 226) (Fin 459) where
  e := A.siteE
  frag := A.fragSites
  sim {F'} r := by
    obtain ⟨f⟩ := DepthOne.nonempty_of_trace_eq_one r.real.toViewRealization.env_trace
    obtain ⟨q₀⟩ := ‹Nonempty Q›
    let e₀ : EM r.Eb := (0, fun _ => f (q₀, dq 0))
    obtain ⟨r0, h0⟩ := A.exists_simI e₀ r.real
    exact ⟨⟨Sb r.Eb, r0⟩, h0⟩

omit [Fintype Q] [DecidableEq Q] in
/-- In a segment, the only injection is the location `1` of the encoder of an injection. -/
theorem segOp_isInj {a : QK Q} {t : ℕ} (h : (segOp a t).IsInj) : a.IsInj ∧ t = 1 := by
  cases a with
  | inj q =>
    refine ⟨trivial, ?_⟩
    change (segInj q t).IsInj at h
    unfold segInj at h
    split_ifs at h with ht
    · interval_cases t <;> first | rfl | exact h.elim
    · exact (ecK_not_isInj q _ h).elim
  | _ => exact (segOp_not_isInj id t h).elim

omit [Fintype Q] [DecidableEq Q] in
/-- The encoder locations of an injection carry no EC gadget. -/
theorem ecPos_eq_none {a : QK Q} (ha : a.IsInj) {t : ℕ} (ht : t < 21) : ecPos a t = none := by
  cases a with
  | inj q =>
    simp only [ecPos]
    split_ifs with h
    · omega
    · rfl
  | _ => exact ha.elim

/-- An injection of the compiled circuit is the location `1` of the segment of an injection. -/
theorem compile_isInj {x : Fin (A.nc + 2)} (h : (A.compile.kind x).IsInj) :
    (A.kind (A.locEq.symm x).1).IsInj ∧ (A.locEq.symm x).2.val = 1 :=
  segOp_isInj h

/-- A location of the compiled circuit placed at the gadget location `a` of `j` is the location
`a` of the segment of `j`. -/
theorem siteE_eq_gad {x : Fin (A.nc + 2)} {j : Fin (n + 2)} {a : Fin 459}
    (h : A.siteE x = DagExRec.Site.gad (Lg := fun _ => Fin 459) j a) :
    (A.locEq.symm x).1 = j ∧ (A.locEq.symm x).2.val = a.val := by
  change A.siteOf (A.locEq.symm x).1 (A.locEq.symm x).2 = _ at h
  unfold siteOf at h
  split_ifs at h
  · exact absurd h (DagExRec.Site.ec_ne_gad _ _ _ _)
  · obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 (Sum.inr_injective h)
    refine ⟨h1, ?_⟩
    subst h1
    exact congrArg Fin.val (eq_of_heq h2)

/-- The location `t < 21` of the segment of an injection is placed at the gadget location `t`
of the injection. -/
theorem siteE_of_isInj {x : Fin (A.nc + 2)} (hI : (A.kind (A.locEq.symm x).1).IsInj)
    (ht : (A.locEq.symm x).2.val < 21) :
    A.siteE x = DagExRec.Site.gad (Lg := fun _ => Fin 459) (A.locEq.symm x).1
      ⟨(A.locEq.symm x).2.val, by omega⟩ := by
  change A.siteOf (A.locEq.symm x).1 (A.locEq.symm x).2 = _
  have hn : ¬ ∃ y, ecPos (A.kind (A.locEq.symm x).1) (A.locEq.symm x).2 = some y ∧
      Layout.HasNext A.blk (A.locEq.symm x).1.val y.1 := by
    rintro ⟨y, hy, -⟩
    rw [ecPos_eq_none hI ht] at hy
    cases hy
  simp only [siteOf, hn, ↓reduceDIte]

omit [Fintype Q] [DecidableEq Q] in
/-- The location `1` of the segment of an injection is an injection. -/
theorem segOp_one_isInj {a : QK Q} (ha : a.IsInj) : (segOp a 1).IsInj := by
  cases a with
  | inj q => exact trivial
  | _ => exact ha.elim

/-- The location `1` of the segment of an injection of `A` is an injection of the compiled
circuit. -/
theorem compile_isInj_of {x : Fin (A.nc + 2)} (hI : (A.kind (A.locEq.symm x).1).IsInj)
    (h1 : (A.locEq.symm x).2.val = 1) : (A.compile.kind x).IsInj := by
  change (segOp (A.kind (A.locEq.symm x).1) (A.locEq.symm x).2).IsInj
  rw [h1]
  exact segOp_one_isInj hI

/-- Two locations of the compiled circuit at the same position of the same segment are equal. -/
theorem eq_of_locEq_symm {x y : Fin (A.nc + 2)} (h1 : (A.locEq.symm x).1 = (A.locEq.symm y).1)
    (h2 : (A.locEq.symm x).2.val = (A.locEq.symm y).2.val) : x = y := by
  apply A.locEq.symm.injective
  generalize A.locEq.symm x = u at h1 h2
  generalize A.locEq.symm y = v at h1 h2
  obtain ⟨j, t⟩ := u
  obtain ⟨j', t'⟩ := v
  simp only at h1 h2
  subst h1
  exact Sigma.ext rfl (heq_of_eq (Fin.ext h2))

/-- The fragile gadget locations are the encoder locations of an injection. -/
theorem mem_fragSites {j : Fin (n + 2)} {a : Fin 459} (ha : a ∈ A.fragSites j) :
    (A.kind j).IsInj ∧ a.val < 21 := by
  unfold fragSites at ha
  split_ifs at ha with h
  · exact ⟨h, (mem_filter.1 ha).2⟩
  · exact absurd ha (notMem_empty a)

variable [Nonempty Q] [Fintype Out] [DecidableEq Out]

/-- A location of the compiled circuit at a fragile location of `j` is the location of the
encoder of the injection `j` at the same position. -/
theorem mem_fragPre {j : Fin (n + 2)} {x : Fin (A.nc + 2)} (hx : x ∈ A.cmLevelF.fragPre j) :
    (A.locEq.symm x).1 = j ∧ (A.kind j).IsInj ∧ (A.locEq.symm x).2.val < 21 := by
  obtain ⟨a, ha, hxa⟩ := CMLevelF.mem_fragPre_iff _ |>.1 hx
  obtain ⟨h1, h2⟩ := A.siteE_eq_gad hxa
  obtain ⟨hI, h21⟩ := A.mem_fragSites ha
  exact ⟨h1, hI, h2 ▸ h21⟩

/-- Only the injections have fragile locations. -/
theorem cmLevelF_frag_eq_empty {j : Fin (n + 2)} (hj : A.injKind j = false) :
    A.cmLevelF.frag j = ∅ := by
  change A.fragSites j = ∅
  have : ¬ (A.kind j).IsInj := by simpa [injKind] using hj
  simp only [fragSites, this, ite_false]

/-- The locations of an exRec outside its fragile locations are not injections. -/
theorem cmLevelF_ord {j : Fin (n + 2)} {x : Fin (A.nc + 2)} (hx : x ∈ A.cmLevelF.exRecPre j)
    (hxf : x ∉ A.cmLevelF.fragPre j) : A.compile.injKind x = false := by
  by_contra h
  have hI : (A.compile.kind x).IsInj := by simpa [injKind] using h
  obtain ⟨hI', h1⟩ := A.compile_isInj hI
  have hs := A.siteE_of_isInj hI' (by omega)
  have hmem : A.siteE x ∈ A.layout.W.exRec (Le := Fin 226) (Lg := fun _ => Fin 459) j
      fun _ => false := CMLevelF.mem_exRecPre_iff _ |>.1 hx
  rw [hs, DagExRec.Wiring.mem_exRec, DagExRec.Wiring.inExRec_gad] at hmem
  refine hxf (CMLevelF.mem_fragPre_iff _ |>.2 ⟨ ⟨(A.locEq.symm x).2.val, by omega⟩, ?_, ?_⟩)
  · change _ ∈ A.fragSites j
    rw [← hmem]
    simp only [fragSites, hI', ite_true, mem_filter, mem_univ, true_and]
    omega
  · change A.siteE x = _
    rw [hs]
    subst hmem
    rfl

/-- Among the fragile locations of a location, at most one is an injection. -/
theorem card_fragPre_inj_le (j : Fin (n + 2)) :
    #((A.cmLevelF.fragPre j).filter fun x => A.compile.injKind x = true) ≤ 1 := by
  refine card_le_one.2 fun x hx y hy => ?_
  obtain ⟨hx, hxI⟩ := mem_filter.1 hx
  obtain ⟨hy, hyI⟩ := mem_filter.1 hy
  have hx1 := (A.compile_isInj (by simpa [injKind] using hxI)).2
  have hy1 := (A.compile_isInj (by simpa [injKind] using hyI)).2
  exact A.eq_of_locEq_symm ((A.mem_fragPre hx).1.trans (A.mem_fragPre hy).1.symm)
    (hx1.trans hy1.symm)

/-- Among the fragile locations of a location, at most `20` are not injections. -/
theorem card_fragPre_ord_le (j : Fin (n + 2)) :
    #((A.cmLevelF.fragPre j).filter fun x => A.compile.injKind x = false) ≤ 20 := by
  have h := card_le_card_of_injOn (s := (A.cmLevelF.fragPre j).filter
      fun x => A.compile.injKind x = false) (t := (range 21).erase 1)
    (fun x => (A.locEq.symm x).2.val) (fun x hx => ?_) (fun x hx y hy hxy => ?_)
  · simpa using h
  · obtain ⟨hx, hxI⟩ := mem_filter.1 hx
    obtain ⟨h1, hI, h21⟩ := A.mem_fragPre hx
    refine mem_erase.2 ⟨fun h => ?_, mem_range.2 h21⟩
    have := A.compile_isInj_of (h1 ▸ hI) h
    simp [injKind, this] at hxI
  · exact A.eq_of_locEq_symm ((A.mem_fragPre (mem_filter.1 hx).1).1.trans
      (A.mem_fragPre (mem_filter.1 hy).1).1.symm) hxy

end QSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} [Fintype Out]
  [DecidableEq Out]

/-- **Theorem 10.4 for the tower of Steane compilations with injections, level reduction.**
Noise of rate `p` on level `l` is simulated on the circuit `A` by noise of rate
`(C p) ^ (2 ^ l) / C` at the ordinary locations and `43 p` at the injections,
`C = C(1363, 2)`. -/
theorem exists_advNoise_towerSpec [Nonempty Q] (A : QSpec Q n Out) {I : Type} [Fintype I]
    {p : ℝ} (hp0 : 0 ≤ p) (hp : ((1363).choose 2 : ℝ) * p ≤ 1 / 2) (l : ℕ)
    (ν : AdvNoise ((towerSpec A l).2.circuit.noisyViewAny (towerSpec A l).2.layout.blk) I)
    (hν : ∀ L, ν.rate L ≤ p) :
    ∃ ν₀ : AdvNoise (A.circuit.noisyViewAny A.layout.blk) I, ν₀.out = ν.out ∧
      ∀ L, ν₀.rate L ≤ if A.injKind L = true then 43 * p
        else 1 / ((1363).choose 2 : ℝ) * (((1363).choose 2 : ℝ) * p) ^ 2 ^ l := by
  obtain ⟨ν₀, h1, h2⟩ := exists_advNoise_zero_cmTowerF (Lb := fun _ => F2)
    (Le := fun _ => Fin 226) (Lg := fun _ => Fin 459)
    (fun k => (towerSpec A k).2.circuit) (fun k => (towerSpec A k).2.layout)
    (fun k => (towerSpec A k).2.cmLevelF) (fun k => (towerSpec A k).2.injKind)
    (fun k _ => (towerSpec A k).2.cmLevelF_frag_eq_empty)
    (fun k _ _ => (towerSpec A k).2.cmLevelF_ord) (N := 20)
    (fun k => (towerSpec A k).2.card_fragPre_inj_le)
    (fun k => (towerSpec A k).2.card_fragPre_ord_le) (by norm_num)
    (card_exRec_towerSpec_le A) hp0 hp l ν hν
  exact ⟨ν₀, h1, fun L => (h2 L).trans_eq (if_congr Iff.rfl (by norm_num) rfl)⟩

end MemTower

end HilbertMB
