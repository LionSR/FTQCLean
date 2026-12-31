/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ToricReadoutProjection

/-!
# Stabilizer syndromes and logical eigenvalues of physical readout words

The measured diagonal Pauli is Z for a computational readout and X for an
X-basis readout. An encoded superposition can produce several ideal labels.
On a simultaneous logical eigenstate each nonzero branch has its eigenlabel.
-/

open Finset Matrix

namespace Toric.Extraction

variable {L : ℕ}

/-- A diagonal observable in the selected readout basis. -/
def Sector.diagonalPauli (s : Sector) (v : Edge L → F2) : Pauli (Edge L) :=
  match s with | .x => Pauli.ofZ v | .z => Pauli.ofX v

/-- A Pauli before the measurement that toggles exactly the specified data bits. -/
def Sector.togglePauli (s : Sector) (v : Edge L → F2) : Pauli (Edge L) :=
  match s with | .x => Pauli.ofX v | .z => Pauli.ofZ v

/-- A classical flip of a physical Z (respectively X) readout is exactly an
effective final X (respectively Z) on the data bra. -/
theorem terminalBra_toggle (s : Sector) (v b : Edge L → F2) :
    terminalBra s v * Pauli.toMatrix (s.togglePauli b) = terminalBra s (v+b) := by
  rw [terminalBra_pauli]
  cases s <;> simp [Sector.togglePauli, Sector.component, terminalPhase, F2.sign]

/-- For the effective X frame the terminal star syndrome is zero. For the
effective Z frame the terminal face syndrome is zero. The other component
is exactly the check boundary inferred from the measured word. -/
theorem toggle_syndrome (s : Sector) (hL : 2 ≤ L) (b : Edge L → F2) :
    Pauli.syndrome (checks hL) (s.togglePauli b) =
      match s with
      | .x => Sum.elim 0 (plaquetteBoundary b)
      | .z => Sum.elim (boundary b) 0 := by
  rw [syndrome_checks]
  have hz : plaquetteBoundary (0 : Edge L → F2) = 0 := (Sector.x.checkBoundary).map_zero
  cases s <;> simp [Sector.togglePauli, hz]

theorem terminalBra_diagonal (s : Sector) (v b : Edge L → F2) :
    terminalBra s v * Pauli.toMatrix (s.diagonalPauli b) =
      F2.sign ℂ (b ⬝ᵥ v) • terminalBra s v := by
  rw [terminalBra_pauli]
  cases s <;> simp [Sector.diagonalPauli, Sector.component, terminalPhase, dotProduct_comm]

private theorem bitSign_injective : Function.Injective (F2.sign ℂ) := by
  intro a b
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
      norm_num [F2.sign, show (1 : F2).val = 1 from rfl]

/-- Born support of a diagonal eigenstate, directly for the physical Kraus bra. -/
theorem terminal_parity_of_eigen (s : Sector) (v b : Edge L → F2) (label : F2)
    (ψ : (Edge L → F2) → ℂ)
    (he : Pauli.toMatrix (s.diagonalPauli b) *ᵥ ψ = F2.sign ℂ label • ψ)
    (hne : (terminalBra s v *ᵥ ψ) () ≠ 0) : b ⬝ᵥ v = label := by
  have h := congrArg (fun f => (terminalBra s v *ᵥ f) ()) he
  simp only [Matrix.mulVec_mulVec, terminalBra_diagonal, Matrix.smul_mulVec, Matrix.mulVec_smul,
    Pi.smul_apply, smul_eq_mul] at h
  exact bitSign_injective (mul_right_cancel₀ hne h)

/-- A nonzero ideal data word has zero inferred CSS check syndrome. -/
theorem idealWord_closed (s : Sector) (hL : 2 ≤ L) (v : Edge L → F2)
    {ψ : (Edge L → F2) → ℂ} (hψ : ψ ∈ (toricCode L hL).toStabCode.codeSpace)
    (hne : (terminalBra s v *ᵥ ψ) () ≠ 0) : s.checkBoundary v = 0 := by
  funext u
  let H := ringRepCheck L hL
  have fixed := (checks_generate hL).mem_codeSpace_iff.mp hψ (s.measuredCheck u)
  cases s with
  | x =>
    change plaquetteBoundary v u = 0
    rw [← zChecks_mulVec_eq_plaquetteBoundary hL]
    apply terminal_parity_of_eigen .x v ((hgpHZ H H).row u) 0 ψ _ hne
    simpa [F2.sign, Sector.diagonalPauli, Sector.measuredCheck, checks, H] using fixed
  | z =>
    change boundary v u = 0
    rw [← checks_mulVec_eq_boundary hL]
    apply terminal_parity_of_eigen .z v ((hgpHX H H).row u) 0 ψ _ hne
    simpa [F2.sign, Sector.diagonalPauli, Sector.measuredCheck, checks, H] using fixed

/-- Two commuting physical logical observables, with both string orientations
available through the binary coefficient pair. -/
def Sector.logicalString (s : Sector) (cut : Site L) (w : F2 × F2) : Edge L → F2 :=
  match s with | .x => loops cut w | .z => dualLoops cut w

theorem logicalString_parity (s : Sector) (v : Edge L → F2) (cut : Site L) (w : F2 × F2) :
    s.logicalString cut w ⬝ᵥ v =
      (s.logicalLabel cut v).1 * w.1 + (s.logicalLabel cut v).2 * w.2 := by
  rw [dotProduct_comm]
  cases s with
  | x => exact dotProduct_loops cut v w
  | z =>
    let e := hgpSwapEquiv (Fin L) (Fin L) (Fin L) (Fin L)
    change v ⬝ᵥ (loops cut.swap w) ∘ e.symm = _
    rw [dotProduct_comp_equiv_symm]
    change dualChain v ⬝ᵥ loops cut.swap w = _
    simpa [dualWinding, Sector.logicalLabel] using dotProduct_loops cut.swap (dualChain v) w

/-- The physical logical eigenvalue condition. Both outcomes may vary for a
superposition; this predicate fixes the two logical bits. -/
def HasReadoutLabel (s : Sector) (cut : Site L) (label : F2 × F2)
    (ψ : (Edge L → F2) → ℂ) : Prop :=
  ∀ w : F2 × F2, Pauli.toMatrix (s.diagonalPauli (s.logicalString cut w)) *ᵥ ψ =
    F2.sign ℂ (label.1*w.1 + label.2*w.2) • ψ

theorem idealWord_label (s : Sector) (cut : Site L) (v : Edge L → F2) (label : F2 × F2)
    {ψ : (Edge L → F2) → ℂ} (he : HasReadoutLabel s cut label ψ)
    (hne : (terminalBra s v *ᵥ ψ) () ≠ 0) : s.logicalLabel cut v = label := by
  have h (w : F2 × F2) := terminal_parity_of_eigen s v _ _ ψ (he w) hne
  apply Prod.ext
  · simpa [logicalString_parity] using h (1,0)
  · simpa [logicalString_parity] using h (0,1)

end Toric.Extraction
