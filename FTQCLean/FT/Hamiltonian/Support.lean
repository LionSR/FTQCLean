/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Model

/-!
# The support of the fault paths of the Hamiltonian model

The proof of Theorem 15.5 expands the evolution of the Hamiltonian model in fault paths and uses,
for every fault path, that the locations outside it are ideal: a fault path with faults at the
locations of `Ω` can only produce outcomes that the circuit with some Pauli faults at the
locations of `Ω` produces with positive probability (Lemma 14.5 in Hilbert space). This file
proves it for the fault-path operators `QHam.HamModel.W` of the model on a circuit with a
schedule: step by step, the evolution with the coupling switched off outside a set of locations
keeps the vectors in the span of the branch vectors of the Pauli-fault circuits
(`QCoh.gens`).

## Main statements

* `QHam.HamModel.stepEvol_mem_span`: one time step keeps the span of the branch vectors.
* `QHam.HamModel.switchedEvolution_mem_span`: the evolution with the coupling switched off
  outside `Ξ` sends the initial state into the span of the branch vectors with faults in `Ξ`.
* `QHam.HamModel.bornLaw_pos_of_W`: the support property of the fault-path operators, in the
  form required by `QCohAKP.wrongProbQ_le_of_cover`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, proof of Theorem 15.5 (p. 309), with Lemma 14.5 for the fault paths.
-/

open Matrix Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

section Gens

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The input `|0…0⟩` of the qubits. -/
abbrev zeroIn : (Q → F2) → ℂ := fun u => if u = 0 then 1 else 0

/-- The branch vectors with faults in a smaller set are branch vectors with faults in a larger
set. -/
theorem gens_mono (β had ph dg : L → Bool) {Φ Φ' : Finset L} (hΦ : Φ ⊆ Φ')
    (P : List (L × CSSTower.Op Q)) :
    gens (H := H) β had ph dg zeroIn Φ P ⊆ gens β had ph dg zeroIn Φ' P :=
  fun _ ⟨s, F, m, h, hF, hs, hrec, e⟩ =>
    ⟨s, F, m, h, fun l hl => hF l fun hl' => hl (hΦ hl'), hs, hrec, e⟩

/-- The initial state is a branch vector of the empty program. -/
theorem initVec_mem_gens (β had ph dg : L → Bool) (Φ : Finset L) (h₀ : H) :
    initVec L Q h₀ ∈ gens β had ph dg zeroIn Φ ([] : List (L × CSSTower.Op Q)) := by
  refine ⟨0, 0, 0, h₀, fun _ _ => rfl, fun _ _ => rfl, rfl, ?_⟩
  rw [initVec, kvec_zero]
  congr 1

/-- The combinations of branch vectors of a program vanish at the registers with a set cell
outside the program. -/
theorem apply_eq_zero_of_mem_span_gens {β had ph dg : L → Bool} {Φ : Finset L}
    {P : List (L × CSSTower.Op Q)} {Ψ : StateSp (Cfg L Q) H}
    (hΨ : Ψ ∈ Submodule.span ℂ (gens β had ph dg zeroIn Φ P)) (p : Cfg L Q) {l : L}
    (hl : l ∉ P.map Prod.fst) (hp : p.1 l = true) : Ψ p = 0 := by
  induction hΨ using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨s, F, m, h, -, hs, -, rfl⟩ := hv
    rw [vec_apply, ite_eq_right_iff]
    intro he
    have := hs l hl
    rw [← he, hp] at this
    exact Bool.noConfusion this
  | zero => rfl
  | add v w _ _ hv hw => rw [PiLp.add_apply, hv, hw, add_zero]
  | smul c v _ hv => rw [PiLp.smul_apply, hv, smul_zero]

/-- **A product of location operators keeps the span of the branch vectors**: if the labels of
`P ++ ys` are distinct, and every location of `ys` carries its ideal operator outside `Φ` and a
local operator in `Φ`, the time-ordered product of the locations of `ys` maps the combinations of
branch vectors of `P` to those of `P ++ ys`. -/
theorem prod_slotOp_mem_span {β had ph dg : L → Bool} {Φ : Finset L}
    (N : L → Bool → Matrix (Q → F2) (Q → F2) ℂ) :
    ∀ (ys P : List (L × CSSTower.Op Q)), ((P ++ ys).map Prod.fst).Nodup →
      (∀ x ∈ ys,
        (x.1 ∉ Φ → N x.1 = fun b => skraus (β x.1) (had x.1) (ph x.1) (dg x.1) x.2 0 b) ∧
          (x.1 ∈ Φ → ∀ b, IsLocalMat (opSupp x.2) (N x.1 b))) →
      ∀ Ψ ∈ Submodule.span ℂ (gens (H := H) β had ph dg zeroIn Φ P),
        (ys.map fun x =>
            slotOp x.1 (N x.1) fun _ => ContinuousLinearMap.id ℂ H).reverse.prod Ψ ∈
          Submodule.span ℂ (gens β had ph dg zeroIn Φ (P ++ ys)) := by
  intro ys
  induction ys with
  | nil =>
    intro P _ _ Ψ hΨ
    simpa using hΨ
  | cons x ys ih =>
    intro P hnd hN Ψ hΨ
    have hx : x.1 ∉ P.map Prod.fst := by
      intro h
      rw [List.map_append, List.map_cons] at hnd
      exact (List.nodup_append.mp hnd).2.2 _ h _ List.mem_cons_self rfl
    have hstep : slotOp x.1 (N x.1) (fun _ => ContinuousLinearMap.id ℂ H) Ψ ∈
        Submodule.span ℂ (gens β had ph dg zeroIn Φ (P ++ [x])) := by
      refine map_mem_span (slotOp x.1 (N x.1) fun _ => ContinuousLinearMap.id ℂ H).toLinearMap
        (fun v hv => ?_) hΨ
      obtain ⟨hid, hloc⟩ := hN x List.mem_cons_self
      by_cases hxΦ : x.1 ∈ Φ
      · exact fault_step x hx hxΦ _ (hloc hxΦ) _ hv
      · change slotOp x.1 (N x.1) _ v ∈ _
        rw [hid hxΦ]
        exact ideal_step x hx hxΦ _ hv
    have h := ih (P ++ [x]) (by simpa using hnd) (fun z hz => hN z (List.mem_cons_of_mem _ hz))
      _ hstep
    rw [List.append_assoc, List.singleton_append] at h
    rw [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton]
    exact h

/-- In a list sorted by a time function, the entries of time before `j + 1` are those of time
before `j`, followed by those of time `j`. -/
theorem filter_lt_succ_of_sorted {α : Type*} (t : α → ℕ) (j : ℕ) :
    ∀ l : List α, l.Pairwise (fun x y => t x ≤ t y) →
      l.filter (fun x => t x < j + 1) =
        l.filter (fun x => t x < j) ++ l.filter (fun x => t x = j)
  | [], _ => rfl
  | x :: l, h => by
    rw [List.pairwise_cons] at h
    have ih := filter_lt_succ_of_sorted t j l h.2
    rw [List.filter_cons, List.filter_cons, List.filter_cons, ih]
    rcases lt_trichotomy (t x) j with hx | hx | hx
    · simp only [hx, Nat.lt_succ_of_lt hx, hx.ne, decide_true, decide_false, ite_true,
        Bool.false_eq_true, ite_false, List.cons_append]
    · have h0 : l.filter (fun y => t y < j) = [] := List.filter_eq_nil_iff.mpr fun y hy => by
        have := h.1 y hy
        simp only [decide_eq_true_eq, not_lt]
        omega
      simp only [hx, lt_irrefl, Nat.lt_succ_self, decide_true, decide_false, ite_true,
        Bool.false_eq_true, ite_false, h0, List.nil_append]
    · simp only [Nat.not_lt.mpr hx.le, Nat.not_lt.mpr hx, hx.ne', decide_false,
        Bool.false_eq_true, ite_false]

end Gens

variable {Out : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace HamModel

variable {D : STower.Circuit Out} {r : ℕ} (M : HamModel D H r)

/-- The locations performed before the time step `j`, in the order of the program. -/
def before (j : ℕ) : List (D.L × CSSTower.Op D.Q) :=
  D.prog.filter fun x => M.time x.1 < j

/-- No location is performed before the first time step. -/
theorem before_zero : M.before 0 = [] := by
  simp [before]

/-- All locations are performed before the end. -/
theorem before_steps : M.before M.steps = D.prog := by
  simp [before, M.time_lt]

/-- The locations before the step `j + 1` are those before the step `j`, followed by those of
the step `j`. -/
theorem before_succ (j : ℕ) : M.before (j + 1) = M.before j ++ M.layer j := by
  exact filter_lt_succ_of_sorted (fun x => M.time x.1) j D.prog M.time_sorted

/-- **One time step keeps the span of the branch vectors**: the evolution of the step `j` with
the coupling switched off outside `Ξ` maps the combinations of branch vectors of the locations
before `j`, with Pauli faults in `Ξ`, to those of the locations before `j + 1`. -/
theorem stepEvol_mem_span (Ξ : Finset (Option D.L)) {j : ℕ} (hj : j < M.steps)
    {Ψ : StateSp (Cfg D.L D.Q) H}
    (hΨ : Ψ ∈ Submodule.span ℂ (gens D.basis D.had D.ph D.dg zeroIn Ξ.eraseNone (M.before j))) :
    M.stepEvol Ξ j Ψ ∈
      Submodule.span ℂ (gens D.basis D.had D.ph D.dg zeroIn Ξ.eraseNone (M.before (j + 1))) := by
  obtain ⟨ι, _, E, N, hid, hloc, hEq⟩ := M.stepEvol_apply_clear Ξ hj
  have hclear : ∀ p : Cfg D.L D.Q, (∃ x ∈ M.layer j, p.1 x.1 = true) → Ψ p = 0 := by
    rintro p ⟨x, hx, hpx⟩
    refine apply_eq_zero_of_mem_span_gens hΨ p (fun hmem => ?_) hpx
    obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hmem
    have h1 := (List.mem_filter.mp hy).2
    have h2 := (M.mem_layer.mp hx).2
    rw [hyx, decide_eq_true_eq] at h1
    omega
  have hnd : ((M.before j ++ M.layer j).map Prod.fst).Nodup := by
    rw [← M.before_succ]
    exact D.nodup.sublist (List.filter_sublist.map _)
  rw [hEq Ψ hclear, M.before_succ]
  refine Submodule.sum_mem _ fun i _ => map_mem_span (qbOp D.L 1 (E i)).toLinearMap
    (fun v hv => ?_) (prod_slotOp_mem_span (N i) (M.layer j) (M.before j) hnd
      (fun x hx => ⟨fun h => hid i x hx (mt Finset.mem_eraseNone.mpr h),
        fun _ b => hloc i x hx b⟩) Ψ hΨ)
  obtain ⟨s, F, m, h, hF, hs, hrec, rfl⟩ := hv
  refine Submodule.subset_span ⟨s, F, m, E i h, hF, hs, hrec, ?_⟩
  change qbOp D.L 1 (E i) (vec _ _ _) = _
  rw [qbOp_vec, one_mulVec]

/-- **The evolution with the coupling switched off outside `Ξ`** sends the initial state into
the span of the branch vectors of the circuit with Pauli faults in `Ξ`. -/
theorem switchedEvolution_mem_span (Ξ : Finset (Option D.L)) (h₀ : H) :
    switchedEvolution M.HS M.HB M.hSB M.cloc M.steps Ξ (initVec D.L D.Q h₀) ∈
      Submodule.span ℂ (gens D.basis D.had D.ph D.dg zeroIn Ξ.eraseNone D.prog) := by
  rw [M.switchedEvolution_eq]
  have key : ∀ j ≤ M.steps, tprod (M.stepEvol Ξ) j (initVec D.L D.Q h₀) ∈
      Submodule.span ℂ (gens D.basis D.had D.ph D.dg zeroIn Ξ.eraseNone (M.before j)) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [NonMarkovianModel.tprod_zero, one_apply_eq_self, M.before_zero]
      exact Submodule.subset_span (initVec_mem_gens _ _ _ _ _ h₀)
    | succ j ih =>
      intro hj
      exact M.stepEvol_mem_span Ξ hj (ih (Nat.le_of_succ_le hj))
  simpa only [M.before_steps] using key M.steps le_rfl

/-- The fault-path operator of `Ω` sends the initial state into the span of the branch vectors
with Pauli faults in `Ω`. -/
theorem W_mem_span (Ω : Finset D.L) (h₀ : H) :
    M.W Ω (initVec D.L D.Q h₀) ∈
      Submodule.span ℂ (gens D.basis D.had D.ph D.dg zeroIn Ω D.prog) := by
  rw [W_eq_limitW, limitW, _root_.sum_apply]
  refine Submodule.sum_mem _ fun Ξ hΞ => ?_
  have hsub : Ξ.eraseNone ⊆ Ω := fun l hl => by
    have := Finset.mem_powerset.mp hΞ (Finset.mem_eraseNone.mp hl)
    simpa using this
  rw [_root_.smul_apply]
  exact Submodule.smul_of_tower_mem _ _
    (Submodule.span_mono (gens_mono _ _ _ _ hsub _) (M.switchedEvolution_mem_span Ξ h₀))

/-- **Lemma 14.5 in Hilbert space for the Hamiltonian model, the support form.** If the
fault-path operator of `Ω` maps the initial state to a vector with a nonzero component at the
register `p.1`, then the circuit with some Pauli fault pattern confined to `Ω` gives the outcome
read from `p.1` positive Born probability. -/
theorem bornLaw_pos_of_W [DecidableEq Out] (Ω : Finset D.L) (h₀ : H) (p : Cfg D.L D.Q)
    (hp : M.W Ω (initVec D.L D.Q h₀) p ≠ 0) :
    ∃ F : D.L → Fault, (∀ l, l ∉ Ω → F l = 0) ∧
      0 < D.bornLaw F (D.readout (regRec D.prog p.1)) := by
  obtain ⟨F, m, hF, hrec, hu⟩ := exists_branch_of_mem_span (M.W_mem_span Ω h₀) p hp
  refine ⟨F, hF, ?_⟩
  rw [kvec_zero] at hu
  have h := bornLaw_pos_of_kcol_ne_zero D F m hu
  rwa [show D.qrecord F m = regRec D.prog p.1 from hrec] at h

end HamModel

end QHam
