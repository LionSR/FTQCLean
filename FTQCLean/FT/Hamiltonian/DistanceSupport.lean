/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CoherentPrefixRuns
import FTQCLean.FT.Hamiltonian.Support
import FTQCLean.FT.Tower.CoherentCliffordFrames

/-!
# The fault paths of the Hamiltonian model are fault runs

For the statistical distance of Theorem 15.5 the support of a fault path is needed in a stronger
form than the branch vectors of Pauli faults: the fault-path operator of `Ω` sends the initial
state to a combination of fault runs on `Ω` tensored with bath vectors (`QCoh.runSpan`), a fault
run being the circuit with the ideal instrument outside `Ω` and arbitrary operators on the qubits
of the location at `Ω`. In the Hamiltonian model the operators of one time step are sums of
products of a bath operator and operators of the locations of the step, and the bath operator
does not depend on the outcomes written into the cells; this is the independence that the
Gram form of Lemma 15.7 uses.

## Main statements

* `QCoh.frames_mono`, `QCoh.runSpan_mono`: fault runs on a fault path are fault runs on a larger
  one.
* `QHam.HamModel.stepEvol_mem_runSpan`, `QHam.HamModel.switchedEvolution_mem_runSpan`: one time
  step, and the evolution with the coupling switched off outside a set of locations.
* `QHam.HamModel.W_mem_runSpan`: the fault-path operators.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, proof of Theorem 15.5 (p. 309) and Lemma 15.7 (p. 312).
-/

open Matrix Finset

namespace QCoh

open CSSTower HTower STower CoherentTower

variable {Out : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Fault runs on a fault path are fault runs on a larger one: the ideal instrument acts on the
qubits of its location. -/
theorem frames_mono (D : STower.Circuit Out) {Φ Φ' : Finset D.L} (h : Φ ⊆ Φ') :
    Frames D Φ ⊆ Frames D Φ' := fun M hM x hx =>
  ⟨fun hx' => (hM x hx).1 fun h' => hx' (h h'), fun _ b => by
    by_cases hxΦ : x.1 ∈ Φ
    · exact (hM x hx).2 hxΦ b
    · rw [(hM x hx).1 hxΦ]
      exact isLocalMat_skraus _ _ _ _ _ _⟩

/-- The span of the fault runs grows with the fault path. -/
theorem runSpan_mono (D : STower.Circuit Out) {Φ Φ' : Finset D.L} (h : Φ ⊆ Φ')
    (P : List (D.L × CSSTower.Op D.Q)) : runSpanP (H := H) D Φ P ≤ runSpanP D Φ' P :=
  Submodule.span_mono fun _ ⟨ξ, ⟨M, hM, hξ⟩, h₀, hw⟩ =>
    ⟨ξ, ⟨M, frames_mono D h hM, hξ⟩, h₀, hw⟩

/-- A fault run vanishes at the registers with a set cell outside its program. -/
theorem runC_apply_eq_zero {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]
    (P : List (L × Op Q)) (M : L → Bool → Matrix (Q → F2) (Q → F2) ℂ) {c : L}
    (hc : c ∉ P.map Prod.fst) (p : Cfg L Q) (hp : p.1 c = true) : runC P M p = 0 := by
  induction P using List.reverseRecOn generalizing p with
  | nil =>
    have hne : p ≠ ((0 : L → Bool), (0 : Q → F2)) := fun he => by simp [he] at hp
    simp [runC, runF, cfg0, hne]
  | append_singleton P x ih =>
    have hcx : c ≠ x.1 := fun he => hc (by simp [he])
    rw [runC_snoc, slotC]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [ih (fun h => hc (by simp [h])) _ (by
      change Function.update p.1 x.1 false c = true
      rwa [Function.update_of_ne hcx]), mul_zero]

/-- The combinations of fault runs of a program, tensored with bath vectors, vanish at the
registers with a set cell outside the program. -/
theorem apply_eq_zero_of_mem_runSpan (D : STower.Circuit Out) {Φ : Finset D.L}
    {P : List (D.L × Op D.Q)} {Ψ : StateSp (Cfg D.L D.Q) H} (hΨ : Ψ ∈ runSpanP (H := H) D Φ P)
    {c : D.L} (hc : c ∉ P.map Prod.fst) (p : Cfg D.L D.Q) (hp : p.1 c = true) : Ψ p = 0 := by
  induction hΨ using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨_, ⟨M, -, rfl⟩, h, rfl⟩ := hv
    change runC P M p • h = 0
    rw [runC_apply_eq_zero P M hc p hp, zero_smul]
  | zero => rfl
  | add v w _ _ hv hw => rw [PiLp.add_apply, hv, hw, add_zero]
  | smul a v _ hv => rw [PiLp.smul_apply, hv, smul_zero]

/-- A bath operator, with the identity on register and qubits, keeps the fault runs. -/
theorem qbOp_one_mem_runSpan (D : STower.Circuit Out) {Φ : Finset D.L}
    {P : List (D.L × Op D.Q)} (E : H →L[ℂ] H) {Ψ : StateSp (Cfg D.L D.Q) H}
    (hΨ : Ψ ∈ runSpanP (H := H) D Φ P) : qbOp D.L 1 E Ψ ∈ runSpanP (H := H) D Φ P := by
  refine map_mem_span (qbOp D.L 1 E).toLinearMap (fun w hw => ?_) hΨ
  obtain ⟨ξ, hξ, h, rfl⟩ := hw
  refine Submodule.subset_span ⟨ξ, hξ, E h, ?_⟩
  ext p
  change qbOp D.L 1 E (tensV ξ h) p = _
  rw [QHam.qbOp_one_apply, tensV_apply, tensV_apply, map_smul]

/-- **A product of location operators keeps the fault runs**: if the labels of `P ++ ys` are
distinct, and every location of `ys` is a location of the circuit carrying its ideal operator
outside `Φ` and a local operator in `Φ`, the time-ordered product of the locations of `ys`, with
the identity on the bath, maps the combinations of fault runs of `P` to those of `P ++ ys`. -/
theorem prod_slotOp_mem_runSpan (D : STower.Circuit Out) {Φ : Finset D.L}
    (N : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ) :
    ∀ (ys P : List (D.L × Op D.Q)), ((P ++ ys).map Prod.fst).Nodup →
      (∀ x ∈ ys, x ∈ D.prog) →
      (∀ x ∈ ys, (x.1 ∉ Φ → N x.1 = idealK D x) ∧
        (x.1 ∈ Φ → ∀ b, IsLocalMat (opSupp x.2) (N x.1 b))) →
      ∀ Ψ ∈ runSpanP (H := H) D Φ P,
        (ys.map fun x =>
            slotOp x.1 (N x.1) fun _ => ContinuousLinearMap.id ℂ H).reverse.prod Ψ ∈
          runSpanP (H := H) D Φ (P ++ ys) := by
  intro ys
  induction ys with
  | nil =>
    intro P _ _ _ Ψ hΨ
    simpa using hΨ
  | cons x ys ih =>
    intro P hnd hprog hN Ψ hΨ
    have hx : x.1 ∉ P.map Prod.fst := by
      intro h
      rw [List.map_append, List.map_cons] at hnd
      exact (List.nodup_append.mp hnd).2.2 _ h _ List.mem_cons_self rfl
    have hxp : x ∈ D.prog := hprog x List.mem_cons_self
    obtain ⟨hid, hloc⟩ := hN x List.mem_cons_self
    have hstep : slotOp x.1 (N x.1) (fun _ => ContinuousLinearMap.id ℂ H) Ψ ∈
        runSpanP (H := H) D Φ (P ++ [x]) := by
      by_cases hxΦ : x.1 ∈ Φ
      · exact fault_step_runC hxp hx hxΦ _ (hloc hxΦ) _ hΨ
      · rw [hid hxΦ]
        exact ideal_step_runC hxp hxΦ _ hΨ
    have h := ih (P ++ [x]) (by simpa using hnd) (fun z hz => hprog z (List.mem_cons_of_mem _ hz))
      (fun z hz => hN z (List.mem_cons_of_mem _ hz)) _ hstep
    rw [List.append_assoc, List.singleton_append] at h
    rw [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton]
    exact h

end QCoh

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace HamModel

variable {D : STower.Circuit Out} {r : ℕ} (M : HamModel D H r)

/-- **One time step keeps the fault runs**: the evolution of the step `j` with the coupling
switched off outside `Ξ` maps the combinations of fault runs of the locations before `j`, on the
fault path `Ξ`, tensored with bath vectors, to those of the locations before `j + 1`. -/
theorem stepEvol_mem_runSpan (Ξ : Finset (Option D.L)) {j : ℕ} (hj : j < M.steps)
    {Ψ : StateSp (Cfg D.L D.Q) H} (hΨ : Ψ ∈ runSpanP D Ξ.eraseNone (M.before j)) :
    M.stepEvol Ξ j Ψ ∈ runSpanP D Ξ.eraseNone (M.before (j + 1)) := by
  obtain ⟨ι, _, E, N, hid, hloc, hEq⟩ := M.stepEvol_apply_clear Ξ hj
  have hclear : ∀ p : Cfg D.L D.Q, (∃ x ∈ M.layer j, p.1 x.1 = true) → Ψ p = 0 := by
    rintro p ⟨x, hx, hpx⟩
    refine apply_eq_zero_of_mem_runSpan D hΨ (fun hmem => ?_) p hpx
    obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hmem
    have h1 := (List.mem_filter.mp hy).2
    have h2 := (M.mem_layer.mp hx).2
    rw [hyx, decide_eq_true_eq] at h1
    omega
  have hnd : ((M.before j ++ M.layer j).map Prod.fst).Nodup := by
    rw [← M.before_succ]
    exact D.nodup.sublist (List.filter_sublist.map _)
  rw [hEq Ψ hclear, M.before_succ]
  exact Submodule.sum_mem _ fun i _ => qbOp_one_mem_runSpan D (E i)
    (prod_slotOp_mem_runSpan D (N i) (M.layer j) (M.before j) hnd
      (fun x hx => (M.mem_layer.mp hx).1)
      (fun x hx => ⟨fun h => hid i x hx (mt Finset.mem_eraseNone.mpr h),
        fun _ b => hloc i x hx b⟩) Ψ hΨ)

/-- **The evolution with the coupling switched off outside `Ξ`** sends the initial state to a
combination of fault runs of the circuit on `Ξ` tensored with bath vectors. -/
theorem switchedEvolution_mem_runSpan (Ξ : Finset (Option D.L)) (h₀ : H) :
    switchedEvolution M.HS M.HB M.hSB M.cloc M.steps Ξ (initVec D.L D.Q h₀) ∈
      runSpanP D Ξ.eraseNone D.prog := by
  rw [M.switchedEvolution_eq]
  have key : ∀ j ≤ M.steps, tprod (M.stepEvol Ξ) j (initVec D.L D.Q h₀) ∈
      runSpanP (H := H) D Ξ.eraseNone (M.before j) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [NonMarkovianModel.tprod_zero, one_apply_eq_self, M.before_zero, initVec_eq_tensV]
      exact Submodule.subset_span ⟨cfg0, ⟨idealM D, idealM_mem_frames D _, rfl⟩, h₀, rfl⟩
    | succ j ih =>
      intro hj
      exact M.stepEvol_mem_runSpan Ξ hj (ih (Nat.le_of_succ_le hj))
  simpa only [M.before_steps] using key M.steps le_rfl

/-- **The fault-path operator of `Ω`** sends the initial state to a combination of fault runs of
the circuit on `Ω` tensored with bath vectors. -/
theorem W_mem_runSpan (Ω : Finset D.L) (h₀ : H) :
    M.W Ω (initVec D.L D.Q h₀) ∈ runSpanP D Ω D.prog := by
  rw [W_eq_limitW, limitW, _root_.sum_apply]
  refine Submodule.sum_mem _ fun Ξ hΞ => ?_
  have hsub : Ξ.eraseNone ⊆ Ω := fun l hl => by
    have := Finset.mem_powerset.mp hΞ (Finset.mem_eraseNone.mp hl)
    simpa using this
  rw [_root_.smul_apply]
  exact Submodule.smul_of_tower_mem _ _
    (runSpan_mono D hsub _ (M.switchedEvolution_mem_runSpan Ξ h₀))

end HamModel

end QHam
