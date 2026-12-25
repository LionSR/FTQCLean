/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CoherentPrefixRuns
import FTQCLean.FT.Hamiltonian.Support
import FTQCLean.FT.Tower.CoherentInputGram

/-!
# The support of the fault paths of the Hamiltonian model from an input vector

`QHam.HamModel.bornLaw_pos_of_W` is the support form of Lemma 14.5 for the Hamiltonian model of
a circuit started on `|0…0⟩`. A tower with magic states starts on a register of magic states, so
this file states the same for an arbitrary vector `φ₀` of the qubits: the fault-path operator of
`Ω` maps `|0⟩ ⊗ φ₀ ⊗ h₀` into the span of the branch vectors, from the input `φ₀`, of the circuit
with Pauli faults confined to `Ω` (`QIn.gensI`).

## Main statements

* `QHam.HamModel.stepEvol_mem_spanI`, `QHam.HamModel.W_mem_spanI`: the spans.
* `QHam.HamModel.recDistI_pos_of_W`: a nonzero component of a fault path at a register gives the
  record of this register positive probability in the circuit with some Pauli fault pattern
  confined to `Ω`, on the input state `|φ₀⟩⟨φ₀|`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.2, Lemma 15.6 with eqs. (15.33)-(15.34) (p. 309), and Lemma 14.5.
-/

open Matrix Finset

namespace QHam

open QCoh QIn CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit MTower

section GensI

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The vectors from `φ₀` with faults in a smaller set are vectors with faults in a larger set. -/
theorem gensI_mono (β had ph dg : L → Bool) (φ₀ : (Q → F2) → ℂ) {Φ Φ' : Finset L}
    (hΦ : Φ ⊆ Φ') (P : List (L × CSSTower.Op Q)) :
    gensI (H := H) β had ph dg φ₀ Φ P ⊆ gensI β had ph dg φ₀ Φ' P :=
  fun _ ⟨s, F, m, h, hF, hs, hrec, e⟩ =>
    ⟨s, F, m, h, fun l hl => hF l fun hl' => hl (hΦ hl'), hs, hrec, e⟩

/-- The vector `|0⟩ ⊗ φ₀ ⊗ h₀` is a vector from `φ₀` of the empty program. -/
theorem vec_zero_mem_gensI (β had ph dg : L → Bool) (φ₀ : (Q → F2) → ℂ) (Φ : Finset L)
    (h₀ : H) :
    vec 0 φ₀ h₀ ∈ gensI β had ph dg φ₀ Φ ([] : List (L × CSSTower.Op Q)) := by
  refine ⟨0, 0, 0, h₀, fun _ _ => rfl, fun _ _ => rfl, rfl, ?_⟩
  congr 1
  change φ₀ = (1 : Matrix (Q → F2) (Q → F2) ℂ) *ᵥ φ₀
  rw [one_mulVec]

/-- The combinations of vectors from `φ₀` of a program vanish at the registers with a set cell
outside the program. -/
theorem apply_eq_zero_of_mem_span_gensI {β had ph dg : L → Bool} {φ₀ : (Q → F2) → ℂ}
    {Φ : Finset L} {P : List (L × CSSTower.Op Q)} {Ψ : StateSp (Cfg L Q) H}
    (hΨ : Ψ ∈ Submodule.span ℂ (gensI β had ph dg φ₀ Φ P)) (p : Cfg L Q) {l : L}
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

/-- **A product of location operators keeps the span of the vectors from `φ₀`**: if the labels
of `P ++ ys` are distinct, and every location of `ys` carries its ideal operator outside `Φ` and
a local operator in `Φ`, the time-ordered product of the locations of `ys` maps the combinations
of vectors from `φ₀` of `P` to those of `P ++ ys`. -/
theorem prod_slotOp_mem_spanI {β had ph dg : L → Bool} {φ₀ : (Q → F2) → ℂ} {Φ : Finset L}
    (N : L → Bool → Matrix (Q → F2) (Q → F2) ℂ) :
    ∀ (ys P : List (L × CSSTower.Op Q)), ((P ++ ys).map Prod.fst).Nodup →
      (∀ x ∈ ys,
        (x.1 ∉ Φ → N x.1 = fun b => skraus (β x.1) (had x.1) (ph x.1) (dg x.1) x.2 0 b) ∧
          (x.1 ∈ Φ → ∀ b, IsLocalMat (opSupp x.2) (N x.1 b))) →
      ∀ Ψ ∈ Submodule.span ℂ (gensI (H := H) β had ph dg φ₀ Φ P),
        (ys.map fun x =>
            slotOp x.1 (N x.1) fun _ => ContinuousLinearMap.id ℂ H).reverse.prod Ψ ∈
          Submodule.span ℂ (gensI β had ph dg φ₀ Φ (P ++ ys)) := by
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
        Submodule.span ℂ (gensI β had ph dg φ₀ Φ (P ++ [x])) := by
      refine map_mem_span (slotOp x.1 (N x.1) fun _ => ContinuousLinearMap.id ℂ H).toLinearMap
        (fun v hv => ?_) hΨ
      obtain ⟨hid, hloc⟩ := hN x List.mem_cons_self
      by_cases hxΦ : x.1 ∈ Φ
      · exact fault_stepI x hx hxΦ _ (hloc hxΦ) _ hv
      · change slotOp x.1 (N x.1) _ v ∈ _
        rw [hid hxΦ]
        exact ideal_stepI x hx hxΦ _ hv
    have h := ih (P ++ [x]) (by simpa using hnd) (fun z hz => hN z (List.mem_cons_of_mem _ hz))
      _ hstep
    rw [List.append_assoc, List.singleton_append] at h
    rw [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton]
    exact h

end GensI

variable {Out : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

namespace HamModel

variable {D : STower.Circuit Out} {r : ℕ} (M : HamModel D H r)

/-- **One time step, from an input vector**: the evolution of the step `j` with the coupling
switched off outside `Ξ` maps the span of the branch vectors from `φ₀` of the locations before
`j` into that of the locations before `j + 1`. -/
theorem stepEvol_mem_spanI (φ₀ : (D.Q → F2) → ℂ) (Ξ : Finset (Option D.L)) {j : ℕ}
    (hj : j < M.steps) {Ψ : StateSp (Cfg D.L D.Q) H}
    (hΨ : Ψ ∈ Submodule.span ℂ
      (gensI D.basis D.had D.ph D.dg φ₀ Ξ.eraseNone (M.before j))) :
    M.stepEvol Ξ j Ψ ∈ Submodule.span ℂ
      (gensI D.basis D.had D.ph D.dg φ₀ Ξ.eraseNone (M.before (j + 1))) := by
  obtain ⟨ι, _, E, N, hid, hloc, hEq⟩ := M.stepEvol_apply_clear Ξ hj
  have hclear : ∀ p : Cfg D.L D.Q, (∃ x ∈ M.layer j, p.1 x.1 = true) → Ψ p = 0 := by
    rintro p ⟨x, hx, hpx⟩
    refine apply_eq_zero_of_mem_span_gensI hΨ p (fun hmem => ?_) hpx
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
    (fun v hv => ?_) (prod_slotOp_mem_spanI (N i) (M.layer j) (M.before j) hnd
      (fun x hx => ⟨fun h => hid i x hx (mt Finset.mem_eraseNone.mpr h),
        fun _ b => hloc i x hx b⟩) Ψ hΨ)
  obtain ⟨s, F, m, h, hF, hs, hrec, rfl⟩ := hv
  refine Submodule.subset_span ⟨s, F, m, E i h, hF, hs, hrec, ?_⟩
  change qbOp D.L 1 (E i) (vec _ _ _) = _
  rw [qbOp_vec, one_mulVec]

/-- **The evolution with the coupling switched off outside `Ξ`** sends `|0⟩ ⊗ φ₀ ⊗ h₀` into the
span of the branch vectors from `φ₀` of the circuit with Pauli faults in `Ξ`. -/
theorem switchedEvolution_mem_spanI (φ₀ : (D.Q → F2) → ℂ) (Ξ : Finset (Option D.L)) (h₀ : H) :
    switchedEvolution M.HS M.HB M.hSB M.cloc M.steps Ξ (vec 0 φ₀ h₀) ∈
      Submodule.span ℂ (gensI D.basis D.had D.ph D.dg φ₀ Ξ.eraseNone D.prog) := by
  rw [M.switchedEvolution_eq]
  have key : ∀ j ≤ M.steps, tprod (M.stepEvol Ξ) j (vec 0 φ₀ h₀) ∈
      Submodule.span ℂ (gensI D.basis D.had D.ph D.dg φ₀ Ξ.eraseNone (M.before j)) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [NonMarkovianModel.tprod_zero, one_apply_eq_self, M.before_zero]
      exact Submodule.subset_span (vec_zero_mem_gensI _ _ _ _ _ _ h₀)
    | succ j ih =>
      intro hj
      exact M.stepEvol_mem_spanI φ₀ Ξ hj (ih (Nat.le_of_succ_le hj))
  simpa only [M.before_steps] using key M.steps le_rfl

/-- The fault-path operator of `Ω` sends `|0⟩ ⊗ φ₀ ⊗ h₀` into the span of the branch vectors from
`φ₀` with Pauli faults in `Ω`. -/
theorem W_mem_spanI (φ₀ : (D.Q → F2) → ℂ) (Ω : Finset D.L) (h₀ : H) :
    M.W Ω (vec 0 φ₀ h₀) ∈ Submodule.span ℂ (gensI D.basis D.had D.ph D.dg φ₀ Ω D.prog) := by
  rw [W_eq_limitW, limitW, _root_.sum_apply]
  refine Submodule.sum_mem _ fun Ξ hΞ => ?_
  have hsub : Ξ.eraseNone ⊆ Ω := fun l hl => by
    have := Finset.mem_powerset.mp hΞ (Finset.mem_eraseNone.mp hl)
    simpa using this
  rw [_root_.smul_apply]
  exact Submodule.smul_of_tower_mem _ _
    (Submodule.span_mono (gensI_mono _ _ _ _ _ hsub _) (M.switchedEvolution_mem_spanI φ₀ Ξ h₀))

/-- **Lemma 14.5 in Hilbert space for the Hamiltonian model from an input vector, the support
form.** If the fault-path operator of `Ω` maps `|0⟩ ⊗ φ₀ ⊗ h₀` to a vector with a nonzero
component at the register `p.1`, then the circuit on the input `|φ₀⟩⟨φ₀|` with some Pauli fault
pattern confined to `Ω` gives the record read from `p.1` positive probability. -/
theorem recDistI_pos_of_W (φ₀ : (D.Q → F2) → ℂ) (Ω : Finset D.L) (h₀ : H) (p : Cfg D.L D.Q)
    (hp : M.W Ω (vec 0 φ₀ h₀) p ≠ 0) :
    ∃ F : D.L → Fault, (∀ l, l ∉ Ω → F l = 0) ∧
      0 < recDistI D (vecMulVec φ₀ (star φ₀)) F (regRec D.prog p.1) := by
  obtain ⟨F, m, hF, hrec, hu⟩ := exists_branch_of_mem_spanI (M.W_mem_spanI φ₀ Ω h₀) p hp
  refine ⟨F, hF, ?_⟩
  rw [recDistI_pure]
  have hrec' : D.qrecord F m = regRec D.prog p.1 := hrec
  refine Finset.sum_pos' (fun m' _ => ?_) ⟨m, Finset.mem_univ _, ?_⟩
  · split_ifs
    · positivity
    · exact le_rfl
  · simp only [hrec', ↓reduceIte]
    exact Finset.sum_pos' (fun _ _ => by positivity)
      ⟨p.2, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr hu) 2⟩

end HamModel

end QHam
