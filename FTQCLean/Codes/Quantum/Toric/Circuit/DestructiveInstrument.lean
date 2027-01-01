/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Toric.Circuit.FaultHistory

/-!
# Destructive measurement after the toric extraction circuit

The sector specifies the Pauli component that changes an outcome. Sector X
therefore reads the data in Z, and sector Z in X. Every data edge is consumed.
The only records before this layer are the noisy extraction outcomes.
-/

open Finset Matrix ManyBody QuantumCircuit

namespace Toric.Extraction

variable {L : ℕ}

private noncomputable def terminalSite (s : Sector) :
    (w : Wire L) → KrausFamily (DataSystem L w) Unit
  | .inl _ => .single (fun _ _ => 1)
  | .inr _ => show KrausFamily F2 Unit from ⟨F2, fun v _ x => match s with
      | .x => if x = v then 1 else 0
      | .z => Qubit.hadamard v x⟩

/-- A parallel destructive data measurement on the same wire geometry as
the extraction circuit. Each measured data edge has its own binary branch. -/
noncomputable def terminalLayer (s : Sector) (L : ℕ) :
    Layer (geometry L) KrausGate (DataSystem L) (fun _ => Unit) :=
  .ofOnsite (terminalSite s)

def terminalWord (s : Sector) (p : (terminalLayer s L).Index) (e : Edge L) : F2 :=
  p.2 ⟨.inr e, by simp [terminalLayer, Layer.ofOnsite]⟩

private noncomputable def terminalIndex (s : Sector) (v : Edge L → F2) :
    (terminalLayer s L).Index :=
  ⟨fun b => False.elim (Finset.notMem_empty _ b.property), fun ⟨w,_⟩ => by
    cases w with
    | inl _ => exact ()
    | inr e => exact v e⟩

/-- There are no unobserved quantum branches of the final readout. -/
noncomputable def terminalWordEquiv (s : Sector) (L : ℕ) :
    (terminalLayer s L).Index ≃ (Edge L → F2) where
  toFun := terminalWord s
  invFun := terminalIndex s
  left_inv p := by
    apply Prod.ext
    · exact funext fun b => False.elim (Finset.notMem_empty _ b.property)
    · funext ⟨w,hw⟩
      cases w <;> rfl
  right_inv _ := rfl

/-- Actual QICLean Kraus bra indexed by the physical data word. -/
noncomputable def terminalBra (s : Sector) (v : Edge L → F2) : Matrix Unit (Edge L → F2) ℂ :=
  ((terminalLayer s L).kraus KrausGate.ev (terminalIndex s v)).submatrix
    (fun _ _ => ()) dataConfig

@[simp] theorem terminalBra_z_apply (v x : Edge L → F2) (i : Unit) :
    terminalBra .x v i x = if x = v then 1 else 0 := by
  unfold terminalBra
  rw [Matrix.submatrix_apply]
  erw [Layer.kraus_ofOnsite (Γ := geometry L) (G := KrausGate) KrausGate.ev
    (terminalSite .x) (terminalIndex .x v)]
  rw [piKronecker_apply, Fintype.prod_sum_type]
  change (∏ _ : Anc L, (1 : ℂ)) * _ = _
  simp only [prod_const_one, one_mul]
  exact (Fintype.prod_boole (p := fun i => x i = v i)).trans (if_congr funext_iff.symm rfl rfl)

theorem terminalBra_x_apply (v x : Edge L → F2) (i : Unit) :
    terminalBra .z v i x = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Fintype.card (Edge L)) *
      F2.sign ℂ (v ⬝ᵥ x) := by
  unfold terminalBra
  rw [Matrix.submatrix_apply]
  erw [Layer.kraus_ofOnsite (Γ := geometry L) (G := KrausGate) KrausGate.ev
    (terminalSite .z) (terminalIndex .z v)]
  rw [piKronecker_apply, Fintype.prod_sum_type]
  change (∏ _ : Anc L, (1 : ℂ)) * ∏ e, Qubit.hadamard (v e) (x e) = _
  simp [Qubit.hadamard, prod_mul_distrib, prod_character]

noncomputable def terminalPhase (s : Sector) (v : Edge L → F2) (E : Pauli (Edge L)) : ℂ :=
  Complex.I ^ E.phase.val * F2.sign ℂ (match s with
    | .x => E.z ⬝ᵥ (v + E.x)
    | .z => v ⬝ᵥ E.x)

private theorem norm_terminalPhase (s : Sector) (v : Edge L → F2) (E : Pauli (Edge L)) :
    ‖terminalPhase s v E‖ = 1 := by simp [terminalPhase, F2.sign]

/-- Pauli covariance of the physical bra in both measurement bases. -/
theorem terminalBra_pauli (s : Sector) (v : Edge L → F2) (E : Pauli (Edge L)) :
    terminalBra s v * Pauli.toMatrix E =
      terminalPhase s v E • terminalBra s (v + s.component E) := by
  ext i x
  rw [mul_pauli, Matrix.smul_apply, smul_eq_mul]
  cases s with
  | x =>
    have he : x + E.x = v ↔ x = v + E.x := by
      constructor <;> intro h
      · rw [← h, add_assoc, F2.vec_add_self, add_zero]
      · rw [h, add_assoc, F2.vec_add_self, add_zero]
    by_cases h : x = v + E.x
    · subst x
      simp [terminalPhase, Sector.component, add_assoc, F2.vec_add_self]
    · simp [Sector.component, he, h]
  | z =>
    simp only [terminalBra_x_apply, terminalPhase, Sector.component, dotProduct_add,
      add_dotProduct, sign_add]
    ring

/-- All noisy repeated outcomes, stopping before consumption of the data. -/
def extractionRecords (hL : 2 ≤ L) : List (List (Fault L)) → Pauli (Edge L) → List (Anc L → F2)
  | [], _ => []
  | fs :: hs, E => (Pauli.syndrome (checks hL) E + (install fs).flip) ::
      extractionRecords hL hs ((install fs).output * E)

@[simp] theorem extractionRecords_length (hL : 2 ≤ L) (hs : List (List (Fault L)))
    (E : Pauli (Edge L)) : (extractionRecords hL hs E).length = hs.length := by
  induction hs generalizing E <;> simp [extractionRecords, *]

/-- Fixed noisy record followed directly by the selected destructive branch. -/
noncomputable def destructiveOperator (s : Sector) (v : Edge L → F2) :
    List (List (Fault L)) → List (Anc L → F2) → Matrix Unit (Edge L → F2) ℂ
  | [], [] => terminalBra s v
  | [], _ :: _ | _ :: _, [] => 0
  | fs :: hs, r :: rs => destructiveOperator s v hs rs * faultyOperator (install fs) r

/-- The scalar depends only on the physical branch. All encoded vectors, and
hence all reference slices of an entangled input, share this same scalar. -/
theorem destructiveOperator_on_encoded (s : Sector) (hL : 2 ≤ L) (v : Edge L → F2)
    (hs : List (List (Fault L))) (rs : List (Anc L → F2)) (E : Pauli (Edge L)) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ ψ ∈ (toricCode L hL).toStabCode.codeSpace,
      destructiveOperator s v hs rs *ᵥ (Pauli.toMatrix E *ᵥ ψ) =
        if rs = extractionRecords hL hs E then
          c • (terminalBra s (v + s.component (evolved hs E)) *ᵥ ψ) else 0 := by
  induction hs generalizing E rs with
  | nil =>
    refine ⟨terminalPhase s v E, norm_terminalPhase .., ?_⟩
    intro ψ _
    cases rs with
    | nil => simp [extractionRecords, destructiveOperator, evolved, Matrix.mulVec_mulVec,
        terminalBra_pauli, Matrix.smul_mulVec]
    | cons r rs => simp [extractionRecords, destructiveOperator]
  | cons fs hs ih =>
    cases rs with
    | nil => exact ⟨1, norm_one, by simp [extractionRecords, destructiveOperator]⟩
    | cons r rs =>
      obtain ⟨c,hc,ih⟩ := ih rs ((install fs).output * E)
      let z := readPhase (r + (install fs).readError) (install fs).finalFrame
      refine ⟨z*c, by rw [norm_mul, hc, norm_readPhase, mul_one], ?_⟩
      intro ψ hψ
      rw [destructiveOperator, ← Matrix.mulVec_mulVec, one_round hL _ _ _ hψ]
      simp only [extractionRecords, List.cons.injEq]
      by_cases h : r = Pauli.syndrome (checks hL) E + (install fs).flip
      · rw [ite_eq_left h, Matrix.mulVec_smul, ih ψ hψ]
        by_cases e : rs = extractionRecords hL hs ((install fs).output * E) <;>
          simp [h, e, evolved, z, smul_smul]
      · simp [h]

end Toric.Extraction
