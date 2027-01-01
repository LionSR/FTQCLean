/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Toric.Circuit.DestructiveReadout
import FTQCLean.FT.Synthesis.Universality.CliffordT

/-!
# Born law of the destructive readout with a finite reference

The ideal comparison uses the same data outcome with the physical binary
shift undone. The weighted sum identity includes all raw ancilla transcripts
and every reported data word. It applies before conditioning on any outcome.
-/

namespace Toric.Extraction.Destructive

open Finset Matrix

variable {L T : ℕ} {R : Type} [Fintype R]

abbrev Raw (L T : ℕ) := Fin T → Anc L → F2

/-- Squared norm of the reference vector left by this physical branch. -/
noncomputable def mass (M : Matrix Unit (Edge L → F2) ℂ) (Ψ : Matrix (Edge L → F2) R ℂ) :=
  ∑ j, ‖(M * Ψ) () j‖ ^ 2

noncomputable def inputMass (Ψ : Matrix (Edge L → F2) R ℂ) := ∑ j, ∑ x, ‖Ψ x j‖ ^ 2

private theorem total_ideal_column (s : Sector) (ψ : (Edge L → F2) → ℂ) :
    ∑ v, ‖(terminalBra s v *ᵥ ψ) ()‖ ^ 2 = ∑ x, ‖ψ x‖ ^ 2 := by
  cases s with
  | x => simp [Matrix.mulVec,dotProduct,ite_mul]
  | z =>
    let H (_ : Edge L) := Qubit.hadamard
    have entry (v x : Edge L → F2) : terminalBra .z v () x = piKronecker H v x := by
      rw [terminalBra_x_apply, piKronecker_apply]
      simp [H,Qubit.hadamard,prod_mul_distrib,prod_character]
    have applyH (v) : (terminalBra .z v *ᵥ ψ) () = (piKronecker H *ᵥ ψ) v :=
      sum_congr rfl fun x _ => congrArg (· * ψ x) (entry v x)
    simp only [applyH]
    have iso : Qubit.hadamardᴴ * Qubit.hadamard = 1 :=
      Unitary.star_mul_self_of_mem Qubit.hadamard_mem_unitaryGroup
    have castSum (f : (Edge L → F2) → ℂ) : ((∑ x, ‖f x‖ ^ 2 : ℝ) : ℂ) =
        ∑ x, star (f x) * f x := by
      push_cast
      exact sum_congr rfl fun x _ => by rw [Complex.star_def,Complex.conj_mul']
    apply Complex.ofReal_injective
    rw [castSum,castSum,sum_star_piKronecker_mulVec_mul]
    simp only [H,iso,piKronecker_one,one_mulVec]

theorem total_ideal (s : Sector) (Ψ : Matrix (Edge L → F2) R ℂ) :
    ∑ v, mass (terminalBra s v) Ψ = inputMass Ψ := by
  unfold mass inputMass
  rw [sum_comm]
  exact sum_congr rfl fun j _ => total_ideal_column s (Ψ.col j)

/-- The only possible extraction transcript for this classical fault history
on encoded input. It has exactly the charged experiment's duration. -/
def raw (hL : 2 ≤ L) (H : ReadoutHistory L) (len : H.rounds.length = T) : Raw L T :=
  fun i => (extractionRecords hL H.rounds 1)[i.val]'(by simp [len])

theorem raw_list (hL : 2 ≤ L) (H : ReadoutHistory L) (len : H.rounds.length = T) :
    List.ofFn (raw hL H len) = extractionRecords hL H.rounds 1 := by
  apply List.ext_getElem
  · simp [len]
  · intros
    simp [raw]

/-- Born mass of one complete physical transcript, including a reference. -/
theorem reported_mass (s : Sector) (hL : 2 ≤ L) (H : ReadoutHistory L) (len : H.rounds.length = T)
    (Ψ : Matrix (Edge L → F2) R ℂ) (enc : ∀ j, Ψ.col j ∈ (toricCode L hL).toStabCode.codeSpace)
    (rs : Raw L T) (v : Edge L → F2) : mass (reportedBra s H (List.ofFn rs) v) Ψ =
      if rs = raw hL H len then mass (terminalBra s (v + H.effective s)) Ψ else 0 := by
  obtain ⟨z,hz,action⟩ := reportedBra_on_reference s hL H (List.ofFn rs) v
  have iff : List.ofFn rs = extractionRecords hL H.rounds 1 ↔ rs = raw hL H len := by
    rw [← raw_list hL H len,List.ofFn_inj]
  unfold mass
  rw [action Ψ enc]
  by_cases h : rs = raw hL H len
  · rw [ite_eq_left (iff.mpr h),ite_eq_left h]
    simp [Matrix.smul_apply,hz]
  · rw [ite_eq_right (mt iff.mp h),ite_eq_right h]
    simp

/-- Integrate any statistic over the actual Born branches by translating an
ideal physical data word. The weights also cover unnormalized input. -/
theorem sum_reported (s : Sector) (hL : 2 ≤ L) (H : ReadoutHistory L) (len : H.rounds.length = T)
    (Ψ : Matrix (Edge L → F2) R ℂ) (enc : ∀ j, Ψ.col j ∈ (toricCode L hL).toStabCode.codeSpace)
    (f : Raw L T → (Edge L → F2) → ℝ) :
    (∑ rs, ∑ v, f rs v * mass (reportedBra s H (List.ofFn rs) v) Ψ) =
      ∑ w, f (raw hL H len) (w + H.effective s) * mass (terminalBra s w) Ψ := by
  classical
  simp only [reported_mass s hL H len Ψ enc,mul_ite,mul_zero]
  rw [sum_eq_single (raw hL H len)]
  · simp only [ite_true]
    let q (w : Edge L → F2) := f (raw hL H len) (w + H.effective s) * mass (terminalBra s w) Ψ
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight (H.effective s)) q)
    apply sum_congr rfl
    intro v _
    simp [q,add_assoc,F2.vec_add_self]
  · intro rs _ hn
    simp [hn]
  · simp

/-- All actual Born branches sum to the input norm squared. -/
theorem reported_total (s : Sector) (hL : 2 ≤ L) (H : ReadoutHistory L) (len : H.rounds.length = T)
    (Ψ : Matrix (Edge L → F2) R ℂ) (enc : ∀ j, Ψ.col j ∈ (toricCode L hL).toStabCode.codeSpace) :
    (∑ rs : Raw L T, ∑ v, mass (reportedBra s H (List.ofFn rs) v) Ψ) = inputMass Ψ := by
  simpa [total_ideal] using sum_reported s hL H len Ψ enc (fun _ _ => 1)

/-- The ideal marginal of the physical coupling, for either logical bit pair. -/
theorem ideal_label_mass (s : Sector) (hL : 2 ≤ L) (H : ReadoutHistory L)
    (len : H.rounds.length = T)
    (Ψ : Matrix (Edge L → F2) R ℂ) (enc : ∀ j, Ψ.col j ∈ (toricCode L hL).toStabCode.codeSpace)
    (cut : Site L) (b : F2 × F2) :
    (∑ rs : Raw L T, ∑ v with s.logicalLabel cut (v + H.effective s) = b,
      mass (reportedBra s H (List.ofFn rs) v) Ψ) =
      ∑ w with s.logicalLabel cut w = b, mass (terminalBra s w) Ψ := by
  simpa only [add_assoc,F2.vec_add_self,add_zero,ite_mul,one_mul,zero_mul,sum_filter] using
    sum_reported s hL H len Ψ enc (fun _ v => if s.logicalLabel cut (v + H.effective s) = b
      then 1 else 0)

theorem ideal_closed_of_mass_ne (s : Sector) (hL : 2 ≤ L) (Ψ : Matrix (Edge L → F2) R ℂ)
    (enc : ∀ j, Ψ.col j ∈ (toricCode L hL).toStabCode.codeSpace) (w : Edge L → F2)
    (positive : mass (terminalBra s w) Ψ ≠ 0) : s.checkBoundary w = 0 := by
  by_contra no
  apply positive
  apply sum_eq_zero
  intro j _
  have hz : (terminalBra s w *ᵥ Ψ.col j) () = 0 :=
    Classical.byContradiction fun nz => no (idealWord_closed s hL w (enc j) nz)
  change ‖(terminalBra s w *ᵥ Ψ.col j) ()‖ ^ 2 = 0
  simp [hz]

end Toric.Extraction.Destructive
