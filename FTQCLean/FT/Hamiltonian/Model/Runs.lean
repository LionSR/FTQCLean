/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Coherent.PrefixRuns
import FTQCLean.FT.Hamiltonian.Model.BathDynamics
import FTQCLean.FT.Hamiltonian.Model.Clifford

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

The second fact is Lemma 15.6 (`HamNoise.HamModel.IsRegular.W_mem_tensSp_of_le`), for the operators
on the cell and the qubits of a location (`HamNoise.cellAlg`): the coupling acts on the qubits only,
the terms of the system Hamiltonian also on the cell, and these operators of two locations of one
time step commute.

## Main definitions

* `HamNoise.cellAlg`: the operators on the cell of a location and on given qubits.
* `HamNoise.HamModel.switched`: the model with the coupling switched off outside a set of locations.
* `QHam.onInit`: fault-path operators on the initial states.

## Main statements

* `HamNoise.isLocal_cliffordData`: the operators at the locations of one time step commute.
* `HamNoise.HamModel.IsRegular.W_mem_runSpan`: the fault-path operators give fault runs.
* `HamNoise.HamModel.IsRegular.W_mem_runSpanF`, `HamNoise.HamModel.bathW_mem_runSpanF`: the same
  from any state of the qubits.
* `HamNoise.HamModel.IsRegular.isFaultFamily`, `HamNoise.HamModel.isFaultFamily_bathEvolution`:
  **the hypotheses of Lemma 15.7 hold for the noise of Definition 15.2.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308), Lemma 15.6 (p. 309), eqs. (15.59)-(15.61).
-/

open Matrix Finset MeasureTheory

namespace QHam

open QCoh CSSTower HTower STower CoherentTower FaultPathExpansion QRead

section Runs

variable {X : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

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

/-- An operator of the bath keeps the states with amplitudes in `F`. -/
theorem matB_one_mem_tensSp [Fintype X] [DecidableEq X] {F : Submodule ℂ (X → ℂ)} (E : H →L[ℂ] H)
    {Ψ : StateSp X H} (hΨ : Ψ ∈ tensSp H F) : matB 1 E Ψ ∈ tensSp H F := by
  refine map_mem_span (matB 1 E).toLinearMap (fun w hw => ?_) hΨ
  obtain ⟨ξ, hξ, h, rfl⟩ := hw
  refine Submodule.subset_span ⟨ξ, hξ, E h, ?_⟩
  change matB 1 E (tensV ξ h) = _
  rw [matB_tensV, one_mulVec]

section Circuit

variable {Out : Type} (D : STower.Circuit Out) (Φ : Finset D.L) (ξ₀ : Cfg D.L D.Q → ℂ)

/-- The fault runs from a state of the qubits with a bath are the states with amplitudes in the span
of the fault runs. -/
theorem runSpanF_eq_tensSp : runSpanF (H := H) D Φ ξ₀ D.prog =
    tensSp H (Submodule.span ℂ ((fun M => runF ξ₀ D.prog M) '' Frames D Φ)) :=
  (tensSp_span _).symm

variable {D Φ ξ₀}

/-- An operator of the bath keeps the fault runs with a bath. -/
theorem matB_one_mem_runSpanF (E : H →L[ℂ] H) {Ψ : StateSp (Cfg D.L D.Q) H}
    (hΨ : Ψ ∈ runSpanF (H := H) D Φ ξ₀ D.prog) :
    matB 1 E Ψ ∈ runSpanF (H := H) D Φ ξ₀ D.prog := by
  rw [runSpanF_eq_tensSp] at hΨ ⊢
  exact matB_one_mem_tensSp E hΨ

end Circuit

/-- A fault run from a state with a clear register is supported on the registers that are clear at
the locations not yet performed. -/
theorem runF_apply_eq_zero {L Q : Type} [DecidableEq L] [Fintype Q] [DecidableEq Q]
    {ξ₀ : Cfg L Q → ℂ}
    (h₀ : ∀ p c, p.1 c = true → ξ₀ p = 0) (P : List (L × CSSTower.Op Q))
    (M : L → Bool → Matrix (Q → F2) (Q → F2) ℂ) {c : L} (hc : c ∉ P.map Prod.fst) (p : Cfg L Q)
    (hp : p.1 c = true) : runF ξ₀ P M p = 0 := by
  induction P using List.reverseRecOn generalizing p with
  | nil => exact h₀ p c hp
  | append_singleton P x ih =>
    have hcx : c ≠ x.1 := fun he => hc (by simp [he])
    rw [runF_snoc, slotC]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [ih (fun h => hc (by simp [h])) _ (by
      change Function.update p.1 x.1 false c = true
      rwa [Function.update_of_ne hcx]), mul_zero]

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

end Runs

end QHam

namespace HamNoise

open QHam QCoh CSSTower HTower STower CoherentTower QRead

/-! ### The operators on the cell and the qubits of a location -/

section Cells

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]

omit [Fintype L] [DecidableEq L] in
/-- **The matrices on a cell and the qubits whose blocks act on the qubits of `S` only.** -/
def localCellMat (S : Finset Q) : Subalgebra ℂ (Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ) where
  carrier := {k | ∀ b b', IsLocalMat S (cellBlock k b b')}
  mul_mem' {k k'} hk hk' b b' := by
    have h : cellBlock (k * k') b b' = ∑ c, cellBlock k b c * cellBlock k' c b' := by
      ext x y
      simp [cellBlock, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]
    rw [h]
    exact isLocalMat_sum _ fun c _ => (hk b c).mul (hk' c b')
  add_mem' hk hk' b b' := (hk b b').add (hk' b b')
  algebraMap_mem' c b b' := by
    have h : cellBlock (algebraMap ℂ (Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ) c) b b' =
        (if b = b' then c else 0) • 1 := by
      ext x y
      by_cases h : b = b' <;> by_cases h' : x = y <;>
        simp [cellBlock, Matrix.algebraMap_matrix_apply, h, h']
    rw [h]
    exact (isLocalMat_one S).smul _

/-- The operators of the matrices on the cell `l` and the qubits. -/
noncomputable def cellHom (l : L) :
    Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ →ₐ[ℂ] Matrix (Cfg L Q) (Cfg L Q) ℂ :=
  (regCell (g := fun _ => ()) (l := l) fun _ _ => rfl).op.comp (Pi.constAlgHom ℂ Unit _)

/-- **The operators on the cell `l` and the qubits of `S`**, the identity on the other cells and
qubits. -/
noncomputable def cellAlg (l : L) (S : Finset Q) : Subalgebra ℂ (Matrix (Cfg L Q) (Cfg L Q) ℂ) :=
  (localCellMat S).map (cellHom l)

theorem cellHom_mulVec (l : L) (k : Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ)
    (ξ : Cfg L Q → ℂ) (p : Cfg L Q) :
    (cellHom l k *ᵥ ξ) p = ∑ b, ∑ y, cellBlock k (p.1 l) b p.2 y *
      ξ (Function.update p.1 l b, y) :=
  (Cell.op_mulVec _ _ ξ p).trans (Fintype.sum_prod_type _)

/-- The operators on the qubits of `S` are among the operators on a cell and these qubits. -/
theorem qubitAlg_le_cellAlg (l : L) (S : Finset Q) : qubitAlg L S ≤ cellAlg l S := by
  rintro _ ⟨N, hN, rfl⟩
  refine ⟨fun c c' => if c.1 = c'.1 then N c.2 c'.2 else 0, fun b b' => ?_, ?_⟩
  · by_cases h : b = b'
    · exact (congrArg (IsLocalMat S) (Matrix.ext fun _ _ => ite_eq_left h)).mpr hN
    · exact (congrArg (IsLocalMat S) (Matrix.ext fun _ _ => ite_eq_right h)).mpr
        (isLocalMat_zero S)
  · refine Matrix.ext_of_mulVec_single fun x' => funext fun p => ?_
    refine (cellHom_mulVec l _ _ p).trans (Eq.trans ?_ (Cell.op_mulVec _ _ _ p).symm)
    rw [sum_eq_single (p.1 l) (fun b _ hb => sum_eq_zero fun y _ => ?_) (by simp)]
    · refine sum_congr rfl fun y _ => ?_
      simp [cellBlock, qubitCell]
    · simp [cellBlock, hb.symm]

/-- The product of operators at two cells, in terms of the blocks of their matrices. -/
theorem cellHom_mul_mulVec {l l' : L} (hl : l ≠ l')
    (k k' : Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ) (ξ : Cfg L Q → ℂ) (p : Cfg L Q) :
    ((cellHom l k * cellHom l' k') *ᵥ ξ) p =
      ∑ b, ∑ b', ∑ y, (cellBlock k (p.1 l) b * cellBlock k' (p.1 l') b') p.2 y *
        ξ (Function.update (Function.update p.1 l b) l' b', y) := by
  rw [← mulVec_mulVec, cellHom_mulVec]
  refine sum_congr rfl fun b _ => ?_
  simp only [cellHom_mulVec, Function.update_of_ne hl.symm, Matrix.mul_apply, mul_sum, sum_mul,
    mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun b' _ => sum_comm

/-- **The operators at different cells and on disjoint sets of qubits commute.** -/
theorem commute_of_mem_cellAlg {l l' : L} (hl : l ≠ l') {S S' : Finset Q} (hS : Disjoint S S')
    {A B : Matrix (Cfg L Q) (Cfg L Q) ℂ} (hA : A ∈ cellAlg l S) (hB : B ∈ cellAlg l' S') :
    Commute A B := by
  obtain ⟨k, hk, rfl⟩ := hA
  obtain ⟨k', hk', rfl⟩ := hB
  refine Matrix.ext_of_mulVec_single fun x' => funext fun p => ?_
  refine (cellHom_mul_mulVec hl k k' _ p).trans
    (Eq.trans ?_ (cellHom_mul_mulVec hl.symm k' k _ p).symm)
  rw [sum_comm]
  refine sum_congr rfl fun b' _ => sum_congr rfl fun b _ => sum_congr rfl fun y _ => ?_
  rw [(hk _ _).commute (hk' _ _) hS, Function.update_comm hl]

/-- On the amplitudes with a clear cell an operator on the cell and the qubits applies the blocks of
its matrix from the clear cell, and writes the outcome into the cell. -/
theorem cellHom_mulVec_of_clear {l : L} (k : Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ)
    {ξ : Cfg L Q → ℂ} (hξ : ∀ p, p.1 l = true → ξ p = 0) :
    cellHom l k *ᵥ ξ = slotC l (fun b => cellBlock k b false) ξ := by
  funext p
  rw [cellHom_mulVec, Fintype.sum_bool,
    sum_eq_zero fun y _ => by rw [hξ _ (Function.update_self _ _ _), mul_zero], zero_add]
  rfl

end Cells

section Data

variable {Out : Type} (D : STower.Circuit Out)

/-- **The data of a circuit of the Clifford tower are local**: the operators on the cell and the
qubits of two locations of one time step commute. -/
theorem isLocal_cliffordData :
    ((cliffordData D).withCoup fun _ l => cellAlg l (opSupp (opOf D l))).IsLocal where
  nodup := D.nodup
  complete := D.complete
  op_mem _ l N hN := by
    have h : Algebra.adjoin ℂ {k | (cliffordData D).IsTerm l k} ≤
        (cellAlg l (opSupp (opOf D l))).comap (cellHom l) :=
      Algebra.adjoin_le fun k hk => ⟨k, hk, rfl⟩
    exact h (hN ())
  commute _ _ _ hl _ hd _ hA _ hB :=
    commute_of_mem_cellAlg (L := D.L) (Q := D.Q) hl hd hA hB

end Data

end HamNoise

namespace HamNoise.HamModel

open QHam QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit
  FaultPathExpansion QRead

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

end Switched

/-! ### The fault runs -/

variable {Out : Type} {D : STower.Circuit Out} {M : HamModel (cliffordData D) H r}

/-- **The fault-path operator of `Φ`** sends a state of the computer with a clear register and any
state of the bath to a combination of fault runs of the circuit on `Φ` tensored with bath vectors,
for integrable terms. -/
theorem IsRegular.W_tensV_mem_runSpanF (hM : M.IsRegular) (Φ : Finset D.L) {ξ₀ : Cfg D.L D.Q → ℂ}
    (hξ₀ : ∀ p c, p.1 c = true → ξ₀ p = 0) (h₀ : H) :
    M.W Φ (tensV ξ₀ h₀) ∈ runSpanF D Φ ξ₀ D.prog := by
  classical
  let S : List D.L → Submodule ℂ (Cfg D.L D.Q → ℂ) := fun l => Submodule.span ℂ
    {ξ | ∃ P P', P ++ P' = D.prog ∧ P'.map Prod.fst = l ∧ ∃ N ∈ Frames D Φ, ξ = runF ξ₀ P N}
  /- One location: it is enough to apply the operator to the fault runs. -/
  have hstep : ∀ i l (A : Matrix (Cfg D.L D.Q) (Cfg D.L D.Q) ℂ),
      (∀ P P' x, P ++ x :: P' = D.prog → x.1 = i → ∀ N ∈ Frames D Φ, ∃ N' ∈ Frames D Φ,
        A *ᵥ runF ξ₀ P N = runF ξ₀ (P ++ [x]) N') → ∀ ξ ∈ S (i :: l), A *ᵥ ξ ∈ S l := by
    intro i l A h
    refine Submodule.span_le (p := (S l).comap A.mulVecLin) |>.2 ?_
    rintro _ ⟨P, P', hP, hl, N, hN, rfl⟩
    obtain ⟨x, P', rfl, hx, rfl⟩ := List.map_eq_cons_iff.1 hl
    obtain ⟨N', hN', e⟩ := h P P' x hP hx N hN
    exact Submodule.subset_span ⟨P ++ [x], P', by rw [← hP]; simp, rfl, N', hN', e⟩
  have hclear : ∀ {P P' x}, P ++ x :: P' = D.prog → x.1 ∉ P.map Prod.fst := by
    intro P P' x hP h
    have hnd := D.nodup
    rw [← hP, List.map_append, List.map_cons] at hnd
    exact (List.nodup_append.1 hnd).2.2 _ h _ List.mem_cons_self rfl
  have hmem : ∀ {P P' x}, P ++ x :: P' = D.prog → x ∈ D.prog := fun hP => by
    rw [← hP]
    simp
  have h0 : ξ₀ ∈ S (cliffordData D).prog :=
    Submodule.subset_span ⟨[], D.prog, rfl, rfl, idealM D, idealM_mem_frames D Φ, rfl⟩
  have key : M.W Φ (tensV ξ₀ h₀) ∈ tensSp H (S []) := by
    refine hM.W_mem_tensSp_of_le (fun l => qubitAlg_le_cellAlg l _) (isLocal_cliffordData D)
      (S := S) (fun _ i l _ hi => hstep i l _ ?_) (fun _ i l _ hi A hA => hstep i l A ?_)
      (tensV_mem_tensSp h0 h₀)
    · rintro P P' x hP rfl N hN
      refine ⟨N, hN, ?_⟩
      have h : M.idealOp x.1 = cellHom x.1 (cellDyson (M.k x.1 ())) := rfl
      rw [h, cellHom_mulVec_of_clear _ fun p => runF_apply_eq_zero hξ₀ P N (hclear hP) p,
        runF_snoc, (hN x (hmem hP)).1 hi, ← opOf_eq D (hmem hP)]
      exact congrArg (fun K => slotC x.1 K _) (funext fun b => Matrix.ext fun u v =>
        M.k_ideal x.1 () b u v)
    · rintro P P' x hP rfl N hN
      obtain ⟨k, hk, rfl⟩ := hA
      refine ⟨Function.update N x.1 fun b => cellBlock k b false, fun y hy => ?_, ?_⟩
      · by_cases hyx : y.1 = x.1
        · refine ⟨fun h => absurd (hyx ▸ hi) h, fun _ b => ?_⟩
          rw [hyx, Function.update_self, ← opOf_eq' D hy, hyx]
          exact hk b false
        · rw [Function.update_of_ne hyx]
          exact hN y hy
      · rw [runF_snoc, Function.update_self,
          runF_congr fun y hy => Function.update_of_ne (fun e : y.1 = x.1 =>
            hclear hP (e ▸ List.mem_map_of_mem hy)) _ _]
        exact cellHom_mulVec_of_clear k fun p => runF_apply_eq_zero hξ₀ P N (hclear hP) p
  rw [runSpanF_eq_tensSp]
  refine tensSp_mono (Submodule.span_le.2 ?_) key
  rintro _ ⟨P, P', hP, hl, N, hN, rfl⟩
  rw [List.map_eq_nil_iff.1 hl, List.append_nil] at hP
  exact Submodule.subset_span ⟨N, hN, by rw [hP]⟩

/-- **The fault-path operator of `Φ`** sends an initial state to a combination of fault runs of the
circuit on `Φ` tensored with bath vectors, for integrable terms. -/
theorem IsRegular.W_mem_runSpan (hM : M.IsRegular) (Φ : Finset D.L) (h₀ : H) :
    M.W Φ (initVec D.L D.Q h₀) ∈ runSpanP (H := H) D Φ D.prog := by
  rw [initVec_eq_tensV]
  refine hM.W_tensV_mem_runSpanF Φ (fun p c hp => ite_eq_right ?_) h₀
  rintro rfl
  exact Bool.false_ne_true hp

/-- **The fault-path operator of `Φ`** sends the register `φ` with any state of the bath to a
combination of fault runs of the circuit on `Φ` tensored with bath vectors, for integrable terms. -/
theorem IsRegular.W_mem_runSpanF (hM : M.IsRegular) (Φ : Finset D.L) (φ : (D.Q → F2) → ℂ)
    (h₀ : H) : M.W Φ (vec 0 φ h₀) ∈ runSpanF D Φ (cfgOf φ) D.prog := by
  rw [vec_eq_tensV]
  exact hM.W_tensV_mem_runSpanF Φ (fun p c hp => ite_eq_right fun h =>
    Bool.false_ne_true ((congrFun h c).symm.trans hp)) h₀

/-- **The same for any dynamics of the bath**, for operators `U s` as its evolution by itself,
whatever its Hamiltonian, and a coupling integrable in its interaction picture. -/
theorem bathW_mem_runSpanF {U : ℝ → H →L[ℂ] H} (hM : (M.interactionPicture U).IsRegular)
    (Φ : Finset D.L) (φ : (D.Q → F2) → ℂ) (h₀ : H) :
    M.bathW U Φ (vec 0 φ h₀) ∈ runSpanF D Φ (cfgOf φ) D.prog :=
  matB_one_mem_runSpanF (U M.steps) (hM.W_mem_runSpanF Φ φ h₀)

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
  ⟨fun Φ h₀ => hM.W_mem_runSpan Φ h₀,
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
  exact ⟨fun Φ h₀ => matB_one_mem_runSpanF (U M.steps) (hM.W_mem_runSpan Φ h₀),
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
