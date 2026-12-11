/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Hamiltonian.Model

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

/-- The branch vectors with faults in a smaller set are branch vectors with faults in a larger
set. -/
theorem gens_mono (β had ph dg : L → Bool) {Φ Φ' : Finset L} (hΦ : Φ ⊆ Φ')
    (P : List (L × CSSTower.Op Q)) :
    gens (H := H) β had ph dg Φ P ⊆ gens β had ph dg Φ' P :=
  fun _ ⟨s, F, m, h, hF, hs, hrec, e⟩ =>
    ⟨s, F, m, h, fun l hl => hF l fun hl' => hl (hΦ hl'), hs, hrec, e⟩

-- SKEL unit=g15.ham_support size=S route=the first step of the induction in
--   QCoh.mem_span_gens_prod: s = 0, F = 0, any m; the column of the empty program is the
--   indicator of 0
/-- The initial state is a branch vector of the empty program. -/
theorem initVec_mem_gens (β had ph dg : L → Bool) (Φ : Finset L) (h₀ : H) :
    initVec L Q h₀ ∈ gens β had ph dg Φ ([] : List (L × CSSTower.Op Q)) := by
  sorry

-- SKEL unit=g15.ham_support size=S route=Submodule.span_induction; a branch vector vec s φ h
--   vanishes at p unless p.1 = s (vec_apply), and s is clear outside the program
/-- The combinations of branch vectors of a program vanish at the registers with a set cell
outside the program. -/
theorem apply_eq_zero_of_mem_span_gens {β had ph dg : L → Bool} {Φ : Finset L}
    {P : List (L × CSSTower.Op Q)} {Ψ : StateSp (Cfg L Q) H}
    (hΨ : Ψ ∈ Submodule.span ℂ (gens β had ph dg Φ P)) (p : Cfg L Q) {l : L}
    (hl : l ∉ P.map Prod.fst) (hp : p.1 l = true) : Ψ p = 0 := by
  sorry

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

-- SKEL unit=g15.ham_support size=S route=induction on D.prog with M.time_sorted
--   (List.pairwise_cons): after a location of time ≥ j no location has time < j, after one of
--   time > j none has time ≤ j (List.filter_eq_nil_iff)
/-- The locations before the step `j + 1` are those before the step `j`, followed by those of
the step `j`. -/
theorem before_succ (j : ℕ) : M.before (j + 1) = M.before j ++ M.layer j := by
  sorry

-- SKEL unit=g15.ham_support size=M route=the cells of the layer are clear on Ψ
--   (apply_eq_zero_of_mem_span_gens, D.nodup), so stepEvol_apply_clear applies. For every term
--   go through the layer from the left (before_succ, induction on a prefix of the layer with
--   List.reverse_append): ideal_step with A = fun _ => id at the locations outside Ξ
--   (Finset.mem_eraseNone), fault_step at the others, each lifted to spans by map_mem_span;
--   qbOp 1 E maps a branch vector to a branch vector (qbOp_vec, one_mulVec)
/-- **One time step keeps the span of the branch vectors**: the evolution of the step `j` with
the coupling switched off outside `Ξ` maps the combinations of branch vectors of the locations
before `j`, with Pauli faults in `Ξ`, to those of the locations before `j + 1`. -/
theorem stepEvol_mem_span (Ξ : Finset (Option D.L)) {j : ℕ} (hj : j < M.steps)
    {Ψ : StateSp (Cfg D.L D.Q) H}
    (hΨ : Ψ ∈ Submodule.span ℂ (gens D.basis D.had D.ph D.dg Ξ.eraseNone (M.before j))) :
    M.stepEvol Ξ j Ψ ∈
      Submodule.span ℂ (gens D.basis D.had D.ph D.dg Ξ.eraseNone (M.before (j + 1))) := by
  sorry

-- SKEL unit=g15.ham_support size=S route=switchedEvolution_eq and induction on the number of
--   steps j ≤ M.steps (tprod_succ) with stepEvol_mem_span; start: initVec_mem_gens and
--   before_zero; end: before_steps
/-- **The evolution with the coupling switched off outside `Ξ`** sends the initial state into
the span of the branch vectors of the circuit with Pauli faults in `Ξ`. -/
theorem switchedEvolution_mem_span (Ξ : Finset (Option D.L)) (h₀ : H) :
    switchedEvolution M.HS M.HB M.hSB M.cloc M.steps Ξ (initVec D.L D.Q h₀) ∈
      Submodule.span ℂ (gens D.basis D.had D.ph D.dg Ξ.eraseNone D.prog) := by
  sorry

-- SKEL unit=g15.ham_support size=S route=W and limitW are sums over Ξ ⊆ Ω.map some of integer
--   multiples of switched evolutions; Ξ.eraseNone ⊆ Ω (Finset.eraseNone_map_some and
--   monotonicity), gens_mono with Submodule.span_mono, sum_mem and smul_mem
/-- The fault-path operator of `Ω` sends the initial state into the span of the branch vectors
with Pauli faults in `Ω`. -/
theorem W_mem_span (Ω : Finset D.L) (h₀ : H) :
    M.W Ω (initVec D.L D.Q h₀) ∈
      Submodule.span ℂ (gens D.basis D.had D.ph D.dg Ω D.prog) := by
  sorry

-- SKEL unit=g15.ham_support size=S route=as QCoh.QNoise.bornLaw_pos_of_pathOp_ne_zero:
--   W_mem_span, exists_branch_of_mem_span, bornLaw_pos_of_kcol_ne_zero
/-- **Lemma 14.5 in Hilbert space for the Hamiltonian model, the support form.** If the
fault-path operator of `Ω` maps the initial state to a vector with a nonzero component at the
register `p.1`, then the circuit with some Pauli fault pattern confined to `Ω` gives the outcome
read from `p.1` positive Born probability. -/
theorem bornLaw_pos_of_W [DecidableEq Out] (Ω : Finset D.L) (h₀ : H) (p : Cfg D.L D.Q)
    (hp : M.W Ω (initVec D.L D.Q h₀) p ≠ 0) :
    ∃ F : D.L → Fault, (∀ l, l ∉ Ω → F l = 0) ∧
      0 < D.bornLaw F (D.readout (regRec D.prog p.1)) := by
  sorry

end HamModel

end QHam
