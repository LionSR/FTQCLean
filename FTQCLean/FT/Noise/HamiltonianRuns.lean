/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CoherentPrefixRuns
import FTQCLean.FT.Hamiltonian.DistanceSupport
import FTQCLean.FT.Noise.HamiltonianBathDynamics
import FTQCLean.FT.Noise.HamiltonianLimit

/-!
# The fault paths of the Hamiltonian noise model are fault runs

Lemma 15.7 uses of the Hamiltonian noise two facts on the fault-path operators `W_Φ` of a circuit:
they are locally bounded, and `W_Φ` performs the ideal circuit outside `Φ`, in the form that it
sends an initial state to a combination of fault runs on `Φ` tensored with bath vectors
(`QCoh.runSpan`). This file proves both for the noise of Definition 15.2 on a circuit of the
Clifford tower (`HamNoise.HamModel` on `HamNoise.cliffordData`), in two forms:

* for integrable terms, the condition under which the evolution exists as a Dyson series
  (`HamNoise.HamModel.IsRegular.isFaultFamily`);
* for any unitary dynamics of the bath and a coupling integrable in its interaction picture
  (`HamNoise.HamModel.isFaultFamily_bathEvolution`), so that nothing is assumed on the Hamiltonian
  of the bath.

For terms continuous during each time step the second fact is
`QHam.HamModel.switchedEvolution_mem_runSpan`. The states with amplitudes in a given space are a
closed set (`QHam.isClosed_tensSp`), so the fact passes to integrable terms, which are limits in
`L¹` of terms continuous during each step; the coupling switched off outside a set of locations is
again a model (`HamNoise.HamModel.switched`).

## Main definitions

* `HamNoise.HamModel.switched`: the model with the coupling switched off outside a set of locations.
* `QHam.onInit`: fault-path operators on the initial states.

## Main statements

* `QHam.isClosed_tensSp`, `QHam.isClosed_runSpan`: the states with amplitudes in a given space, and
  the fault runs with a bath, are closed sets.
* `HamNoise.HamModel.IsRegular.W_apply_mem`: closed conditions on the fault-path operators.
* `HamNoise.HamModel.IsRegular.W_mem_runSpan`: the fault-path operators give fault runs.
* `HamNoise.HamModel.IsRegular.isFaultFamily`, `HamNoise.HamModel.isFaultFamily_bathEvolution`:
  **the hypotheses of Lemma 15.7 hold for the noise of Definition 15.2.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308), Lemma 15.6 (p. 309), eqs. (15.59)-(15.61).
-/

open Matrix Finset MeasureTheory

namespace QHam

open QCoh CSSTower HTower STower CoherentTower FaultPathExpansion

section Closed

variable {X : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The lift of a linear map of amplitude vectors to states with a bath is continuous. -/
theorem continuous_liftH [Fintype X] [DecidableEq X] {Y : Type} (D : (X → ℂ) →ₗ[ℂ] (Y → ℂ)) :
    Continuous (liftH (H := H) D) := by
  unfold liftH
  fun_prop

/-- **The states with amplitudes in `F` are a closed set**: they are the states fixed by a
projection of the amplitude vectors onto `F`. -/
theorem isClosed_tensSp [Finite X] (F : Submodule ℂ (X → ℂ)) :
    IsClosed (tensSp H F : Set (StateSp X H)) := by
  classical
  have := Fintype.ofFinite X
  obtain ⟨P, hF, hP⟩ : ∃ P : (X → ℂ) →ₗ[ℂ] (X → ℂ), (∀ ξ, P ξ ∈ F) ∧ ∀ ξ ∈ F, P ξ = ξ := by
    obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective F.subtype F.ker_subtype
    exact ⟨F.subtype ∘ₗ g, fun ξ => (g ξ).property, fun ξ hξ =>
      congrArg Subtype.val (LinearMap.congr_fun hg ⟨ξ, hξ⟩)⟩
  have e : (tensSp H F : Set (StateSp X H)) = {Ψ | liftH P Ψ = Ψ} := by
    ext Ψ
    constructor
    · intro hΨ
      refine Submodule.span_induction (p := fun Ψ _ => liftH P Ψ = Ψ) ?_ ?_ ?_ ?_ hΨ
      · rintro _ ⟨ξ, hξ, h, rfl⟩
        rw [liftH_tensV, hP ξ hξ]
      · exact liftH_zero P
      · intro Ψ Ψ' _ _ h h'
        rw [liftH_add, h, h']
      · intro c Ψ _ h
        rw [liftH_smul, h]
    · intro hΨ
      have hs : liftH P Ψ = ∑ x, tensV (P (Pi.single x 1)) (Ψ x) := by
        ext y
        rw [liftH_apply, WithLp.ofLp_sum, Finset.sum_apply]
        rfl
      rw [SetLike.mem_coe, ← show liftH P Ψ = Ψ from hΨ, hs]
      exact Submodule.sum_mem _ fun x _ => tensV_mem_tensSp (hF _) _
  rw [e]
  exact isClosed_eq (continuous_liftH _) continuous_id

/-- The states with amplitudes in the span of `S` are the combinations of products of vectors of
`S` and bath vectors. -/
theorem tensSp_span (S : Set (X → ℂ)) : tensSp H (Submodule.span ℂ S) =
    Submodule.span ℂ {w | ∃ ξ ∈ S, ∃ h : H, w = tensV ξ h} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨ξ, hξ, h, rfl⟩
    let f : (X → ℂ) →ₗ[ℂ] StateSp X H :=
      { toFun := fun ξ => tensV ξ h
        map_add' := fun ξ ξ' => by
          ext p
          simp [tensV_apply, add_smul]
        map_smul' := fun c ξ => by
          ext p
          simp [tensV_apply, mul_smul] }
    have hS : S ⊆ (Submodule.span ℂ {w | ∃ ξ ∈ S, ∃ h : H, w = tensV ξ h}).comap f :=
      fun ξ hξ => Submodule.subset_span ⟨ξ, hξ, h, rfl⟩
    exact Submodule.span_le.2 hS hξ
  · rintro _ ⟨ξ, hξ, h, rfl⟩
    exact ⟨ξ, Submodule.subset_span hξ, h, rfl⟩

/-- The fault runs of a circuit with a bath are the states with amplitudes in the span of the fault
runs. -/
theorem runSpan_eq_tensSp {Out : Type} (D : STower.Circuit Out) (Φ : Finset D.L) :
    runSpanP (H := H) D Φ D.prog = tensSp H (runSpanC D Φ) :=
  (tensSp_span _).symm

/-- **The fault runs of a circuit on a fault path, with a bath, are a closed set.** -/
theorem isClosed_runSpan {Out : Type} (D : STower.Circuit Out) (Φ : Finset D.L) :
    IsClosed (runSpanP (H := H) D Φ D.prog : Set (StateSp (Cfg D.L D.Q) H)) := by
  rw [runSpan_eq_tensSp]
  exact isClosed_tensSp _

/-- An operator of the bath keeps the states with amplitudes in `F`. -/
theorem matB_one_mem_tensSp [Fintype X] [DecidableEq X] {F : Submodule ℂ (X → ℂ)} (E : H →L[ℂ] H)
    {Ψ : StateSp X H} (hΨ : Ψ ∈ tensSp H F) : matB 1 E Ψ ∈ tensSp H F := by
  refine map_mem_span (matB 1 E).toLinearMap (fun w hw => ?_) hΨ
  obtain ⟨ξ, hξ, h, rfl⟩ := hw
  refine Submodule.subset_span ⟨ξ, hξ, E h, ?_⟩
  change matB 1 E (tensV ξ h) = _
  rw [matB_tensV, one_mulVec]

/-- An operator of the bath keeps the fault runs with a bath. -/
theorem matB_one_mem_runSpan {Out : Type} (D : STower.Circuit Out) {Φ : Finset D.L}
    (E : H →L[ℂ] H) {Ψ : StateSp (Cfg D.L D.Q) H} (hΨ : Ψ ∈ runSpanP (H := H) D Φ D.prog) :
    matB 1 E Ψ ∈ runSpanP (H := H) D Φ D.prog := by
  rw [runSpan_eq_tensSp] at hΨ ⊢
  exact matB_one_mem_tensSp E hΨ

/-- **The initial states**: a state of the bath with the clear register and the qubits in `|0…0⟩`,
as an isometry. -/
noncomputable def initI (L Q : Type) [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    H →ₗᵢ[ℂ] StateSp (Cfg L Q) H where
  toFun := initVec L Q
  map_add' h h' := by
    ext p
    simp [initVec_eq_tensV, tensV_apply]
  map_smul' c h := by
    rw [initVec_eq_tensV, initVec_eq_tensV, ← smul_tensV]
    rfl
  norm_map' := norm_initVec L Q

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]

/-- **Fault-path operators on the initial states**: the operators `W Φ` as a function of the state
of the bath, with the clear register and the qubits in `|0…0⟩`. -/
noncomputable def onInit (W : Finset L → CoherentTower.Op (Cfg L Q) H) (Φ : Finset L) :
    H →L[ℂ] StateSp (Cfg L Q) H :=
  W Φ ∘L (initI L Q H).toContinuousLinearMap

theorem onInit_apply (W : Finset L → CoherentTower.Op (Cfg L Q) H) (Φ : Finset L) (h₀ : H) :
    onInit W Φ h₀ = W Φ (initVec L Q h₀) :=
  rfl

theorem sum_onInit (W : Finset L → CoherentTower.Op (Cfg L Q) H) (s : Finset (Finset L)) :
    ∑ Φ ∈ s, onInit W Φ = (∑ Φ ∈ s, W Φ) ∘L (initI L Q H).toContinuousLinearMap := by
  ext h₀ : 1
  rw [_root_.sum_apply, ContinuousLinearMap.comp_apply, _root_.sum_apply]
  rfl

theorem sum_onInit_apply (W : Finset L → CoherentTower.Op (Cfg L Q) H) (s : Finset (Finset L))
    (h₀ : H) : (∑ Φ ∈ s, onInit W Φ) h₀ = (∑ Φ ∈ s, W Φ) (initVec L Q h₀) := by
  rw [sum_onInit]
  rfl

/-- On the initial states a locally bounded family stays locally bounded. -/
theorem isLocallyBounded_onInit {W : Finset L → CoherentTower.Op (Cfg L Q) H} {q : L → ℝ}
    (h : IsLocallyBounded W q) : IsLocallyBounded (onInit W) q := by
  intro S
  rw [sum_onInit]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (LinearIsometry.norm_toContinuousLinearMap_le _)).trans (h S))

end Closed

end QHam

namespace HamNoise.HamModel

open QHam QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit
  FaultPathExpansion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {r : ℕ}

/-! ### The coupling switched off outside a set of locations -/

section Switched

variable {I : Interface} (M : HamModel I H r)

/-- **The model with the coupling switched off outside `Ξ`**: the coupling terms are kept during the
time steps in which they belong to a location of `Ξ`. -/
noncomputable def switched (Ξ : Finset (Option I.Loc)) : HamModel I H r :=
  { M with
    hSB := switchOff M.hSB M.cloc Ξ
    hSB_isSelfAdjoint := fun a s => by
      unfold switchOff
      split_ifs
      exacts [M.hSB_isSelfAdjoint a s, .zero _]
    cloc := fun j a => if M.cloc j a ∈ Ξ then M.cloc j a else none
    cloc_some := fun j hj a l h => by
      by_cases ha : M.cloc j a ∈ Ξ
      · rw [ite_eq_left ha] at h
        refine ⟨(M.cloc_some j hj a l h).1, fun s hs => ?_⟩
        rw [switchOff, (floor_fract_natCast_add j hs).1, ite_eq_left ha]
        exact (M.cloc_some j hj a l h).2 s hs
      · rw [ite_eq_right ha] at h
        exact absurd h (by simp)
    cloc_none := fun j hj a h s hs => by
      rw [switchOff, (floor_fract_natCast_add j hs).1]
      split_ifs with ha
      · rw [ite_eq_left ha] at h
        exact M.cloc_none j hj a h s hs
      · rfl }

/-- The evolution with the coupling switched off outside `Ξ` is that of a model. -/
theorem evolution_switched (Ξ : Finset (Option I.Loc)) : (M.switched Ξ).evolution =
    regEvolution M.HS (fun s => matB 1 (M.HB s)) M.hSB M.cloc M.steps Ξ :=
  rfl

variable {M}

/-- The terms stay integrable when the coupling is switched off outside a set of locations. -/
theorem IsRegular.switched (hM : M.IsRegular) (Ξ : Finset (Option I.Loc)) :
    (M.switched Ξ).IsRegular where
  k_integrable := hM.k_integrable
  HB_integrable := hM.HB_integrable
  hSB_integrable a := (intervalIntegrable_iff_integrableOn_Icc_of_le (Nat.cast_nonneg _)).1
    (intervalIntegrable_switchOff
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (Nat.cast_nonneg _)).2
        (hM.hSB_integrable a)) Ξ)

/-- If the coupling terms belong to locations of `Ξ` only, switching off the coupling outside `Ξ`
changes nothing. -/
theorem regEvolution_eq_evolution {Ξ : Finset (Option I.Loc)} (h : ∀ j a, M.cloc j a ∈ Ξ) :
    regEvolution M.HS (fun s => matB 1 (M.HB s)) M.hSB M.cloc M.steps Ξ = M.evolution := by
  simp only [regEvolution, switchOff, h, ite_true]
  rfl

end Switched

/-! ### The fault runs -/

variable {Out : Type} {D : STower.Circuit Out} {M : HamModel (cliffordData D) H r}

/-- **Closed conditions on the fault-path operators**: let `F Φ` be closed spaces of states that
increase with `Φ`. If for all terms continuous during each time step the evolution with the coupling
switched off outside `Ξ` sends the state `Ψ` into `F Ξ`, then for integrable terms the fault-path
operator of `Φ` sends `Ψ` into `F Φ`. -/
theorem IsRegular.W_apply_mem (hM : M.IsRegular) {η : ℝ}
    (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η) {Ψ : StateSp (Cfg D.L D.Q) H}
    {F : Finset D.L → Submodule ℂ (StateSp (Cfg D.L D.Q) H)} (hF : Monotone F)
    (hcl : ∀ Φ, IsClosed (F Φ : Set (StateSp (Cfg D.L D.Q) H)))
    (h : ∀ (M' : QHam.HamModel D H r) (Ξ : Finset (Option D.L)),
      switchedEvolution M'.HS M'.HB M'.hSB M'.cloc M'.steps Ξ Ψ ∈ F Ξ.eraseNone) (Φ : Finset D.L) :
    M.W Φ Ψ ∈ F Φ := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · rw [show M.W Φ Ψ = 0 from PiLp.ext fun _ => Subsingleton.elim _ _]
    exact Submodule.zero_mem _
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 0 ⟨le_rfl, Nat.cast_nonneg _⟩)
  rw [W, regW, _root_.sum_apply]
  refine (F Φ).sum_mem fun Ξ hΞ => ?_
  have hsub : Ξ.eraseNone ≤ Φ := fun l hl => by
    simpa using Finset.mem_powerset.mp hΞ (Finset.mem_eraseNone.mp hl)
  rw [_root_.smul_apply]
  refine (F Φ).smul_of_tower_mem _ (hF hsub ((hM.switched Ξ).evolution_mem_of_isClosed (η := η)
    (fun a s hs => ?_) (S := {U | U Ψ ∈ F Ξ.eraseNone}) ((hcl _).preimage (by fun_prop))
    fun M' hM' _ _ hc _ => ?_))
  · change ‖switchOff M.hSB M.cloc Ξ a s‖ ≤ η
    unfold switchOff
    split_ifs
    · exact hη a s hs
    · rwa [norm_zero]
  · have hcl : ∀ j a, M'.cloc j a ∈ insert none Ξ := fun j a => by
      rw [hc]
      change (if M.cloc j a ∈ Ξ then M.cloc j a else none) ∈ _
      split_ifs with h
      · exact mem_insert_of_mem h
      · exact mem_insert_self _ _
    have h := h ⟨M', hM'⟩ (insert none Ξ)
    have e : (insert none Ξ).eraseNone = Ξ.eraseNone := by
      ext l
      simp
    rw [e] at h
    change M'.evolution Ψ ∈ F Ξ.eraseNone
    rw [← regEvolution_eq_evolution hcl,
      regEvolution_eq_switchedEvolution hM'.HS_stepwise hM'.matB_HB_stepwise hM'.hSB_stepwise]
    exact h

/-- **The fault-path operator of `Φ`** sends an initial state to a combination of fault runs of the
circuit on `Φ` tensored with bath vectors, for integrable terms. -/
theorem IsRegular.W_mem_runSpan (hM : M.IsRegular) {η : ℝ}
    (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η) (Φ : Finset D.L) (h₀ : H) :
    M.W Φ (initVec D.L D.Q h₀) ∈ runSpanP (H := H) D Φ D.prog :=
  hM.W_apply_mem hη (F := fun Φ => runSpanP (H := H) D Φ D.prog)
    (fun _ _ h => runSpan_mono D h _) (isClosed_runSpan D)
    (fun M' Ξ => M'.switchedEvolution_mem_runSpan Ξ h₀) Φ

/-- The rate `m η` of a model is nonnegative. -/
theorem rate_nonneg {I : Interface} {M : HamModel I H r} {η : ℝ} {m : ℕ}
    (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η) : 0 ≤ m * η :=
  mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans (hη 0 0 ⟨le_rfl, Nat.cast_nonneg _⟩))

/-- The rate `m η` for at most `m` coupling terms of norm at most `η` at each location. -/
private theorem mul_rate {W : Finset D.L → H →L[ℂ] StateSp (Cfg D.L D.Q) H} {η : ℝ} {m : ℕ}
    (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η)
    (hm : ∀ l, locCount M.cloc M.steps (some l) ≤ m)
    (hW : IsLocallyBounded W fun l => locCount M.cloc M.steps (some l) * η) :
    IsLocallyBounded W fun _ => m * η := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 0 ⟨le_rfl, Nat.cast_nonneg _⟩)
  refine fun S => (hW S).trans (prod_le_prod₀ (fun _ _ => by positivity) fun l _ => ?_)
  gcongr
  exact_mod_cast hm l

/-- **The hypotheses of Lemma 15.7 for the noise of Definition 15.2** (Lemma 15.6): for integrable
terms, with coupling terms of norm at most `η`, at most `m` of them at each location, the
fault-path operators on the initial states perform the ideal circuit outside the fault path and
are locally bounded with the rate `m η`. -/
theorem IsRegular.isFaultFamily (hM : M.IsRegular) {η : ℝ} {m : ℕ}
    (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η)
    (hm : ∀ l, locCount M.cloc M.steps (some l) ≤ m) : IsFaultFamily D (onInit M.W) (m * η) :=
  ⟨fun Φ h₀ => hM.W_mem_runSpan hη Φ h₀,
    mul_rate hη hm (isLocallyBounded_onInit (hM.isLocallyBounded_W hη))⟩

/-- **The hypotheses of Lemma 15.7 for the noise of Definition 15.2 and any dynamics of the bath**:
for unitary operators `U s` as the evolution of the bath by itself, whatever its Hamiltonian, and
a coupling integrable in the interaction picture of the bath, of norm at most `η`, at most `m`
terms at each location, the fault-path operators on the initial states perform the ideal circuit
outside the fault path and are locally bounded with the rate `m η`. -/
theorem isFaultFamily_bathEvolution {U : ℝ → H →L[ℂ] H} (hU : ∀ s, U s ∈ unitary (H →L[ℂ] H))
    (hM : (M.interactionPicture U).IsRegular) {η : ℝ} {m : ℕ}
    (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η)
    (hm : ∀ l, locCount M.cloc M.steps (some l) ≤ m) :
    IsFaultFamily D (onInit (M.bathW U)) (m * η) := by
  have h : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖(M.interactionPicture U).hSB a s‖ ≤ η :=
    fun a s hs => (norm_interactionPicture_hSB hU a s).trans_le (hη a s hs)
  exact ⟨fun Φ h₀ => matB_one_mem_runSpan D (U M.steps) (hM.W_mem_runSpan h Φ h₀),
    mul_rate hη hm (isLocallyBounded_onInit (isLocallyBounded_bathW hU hM hη))⟩

/-- The total operator of a model on the initial states is its evolution. -/
theorem sum_onInit_W (h₀ : H) :
    (∑ Φ, onInit M.W Φ) h₀ = M.evolution (initVec D.L D.Q h₀) := by
  rw [sum_onInit_apply]
  exact congrArg (fun T : CoherentTower.Op (Cfg D.L D.Q) H => T (initVec D.L D.Q h₀)) M.sum_W

/-- The total operator on the initial states is the evolution, for any dynamics of the bath. -/
theorem sum_onInit_bathW (U : ℝ → H →L[ℂ] H) (h₀ : H) :
    (∑ Φ, onInit (M.bathW U) Φ) h₀ = M.bathEvolution U (initVec D.L D.Q h₀) := by
  rw [sum_onInit_apply]
  exact congrArg (fun T : CoherentTower.Op (Cfg D.L D.Q) H => T (initVec D.L D.Q h₀))
    (M.sum_bathW U)

/-- **The evolution preserves the norm**, for any unitary dynamics of the bath. -/
theorem norm_bathEvolution {I : Interface} {M : HamModel I H r} {U : ℝ → H →L[ℂ] H}
    (hU : ∀ s, U s ∈ unitary (H →L[ℂ] H)) (hM : (M.interactionPicture U).IsRegular)
    (Ψ : StateSp I.X H) : ‖M.bathEvolution U Ψ‖ = ‖Ψ‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary (mul_mem (matB_one_left_mem_unitary (hU M.steps))
    hM.evolution_mem_unitary) Ψ

end HamNoise.HamModel
