/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.BiasedNoise.DiagonalCircuit.Repeat

/-!
# Blocks of the phase code through repeated rounds and transversal measurements

A block `B` of the phase code is in the code space when the amplitudes depend on its bits only
through their parity (`DiagCirc.ParDep`). This file shows that the repeated rounds of the
gadgets keep a block in the code space when each round measures a set containing it or disjoint
from it (`parDep_reps`), and that a transversal measurement of `X` on the qubits of a block in the
code space has equal outcomes in the ideal circuit (`ideal_trans_eq`): the logical `Z̄` outcome
`(-1)^{m'}` read by error correction and by the logical `Z̄` measurement.

## Main statements

* `DiagCirc.ParDep.projX_of_not_mem`, `DiagCirc.ParDep.round_disjoint`.
* `DiagCirc.parDep_reps`: the rounds keep the block in the code space.
* `DiagCirc.ideal_trans_eq`: equal outcomes of a transversal measurement of a block in the code
  space.
-/

open Finset

namespace DiagCirc

variable {Q : Type*} [DecidableEq Q]

/-- An `X` measurement outside the block keeps it in the code space. -/
theorem ParDep.projX_of_not_mem {B : Finset Q} {ψ : Vec Q} (h : ParDep B ψ) {q : Q}
    (hq : q ∉ B) (b : Bool) : ParDep B (DiagCirc.projX q b ψ) := by
  intro x y hxy hp
  have hflip : ∀ q' ∉ B, flipAt q x q' = flipAt q y q' := fun q' hq' => by
    by_cases h' : q' = q
    · subst h'; simp [flipAt, hxy q' hq']
    · rw [flipAt_of_ne h', flipAt_of_ne h', hxy q' hq']
  have hpar : par B (flipAt q x) = par B (flipAt q y) := by
    rw [par_flipAt_of_not_mem hq, par_flipAt_of_not_mem hq, hp]
  simp only [DiagCirc.projX, h x y hxy hp, h _ _ hflip hpar]

/-- A round measuring a set disjoint from the block keeps it in the code space. -/
theorem ParDep.round_disjoint {B S : Finset Q} (hBS : Disjoint B S) {a : Q} (ha : a ∉ B)
    {ψ : Vec Q} (h : ParDep B ψ) (b : Bool) :
    ParDep B (DiagCirc.projX a b (fun x => F2.boolSign ℂ (x a && par S x) * ψ x)) := by
  refine ParDep.projX_of_not_mem ?_ ha b
  intro x y hxy hp
  have h1 : par S x = par S y := par_congr fun q hq => hxy q (disjoint_right.mp hBS hq)
  simp only [hxy a ha, h1, h x y hxy hp]

variable [Fintype Q] {β : Type} [Fintype β] {n : ℕ}

/-- **The rounds keep a block in the code space** when each round measures a set containing the
block or disjoint from it (here all rounds measure the same set, the image of `dq`). -/
theorem parDep_reps (dq : β × Fin n → Q) (hdq : Function.Injective dq) (anc : ℕ → Q)
    (hanc : ∀ k p, dq p ≠ anc k) (hinj : Function.Injective anc) {B : Finset Q}
    (hB : B ⊆ ((ords β n).map dq).toFinset ∨ Disjoint B ((ords β n).map dq).toFinset)
    (hancB : ∀ k, anc k ∉ B) {ψ : Vec Q} (hfresh : ∀ k, Fresh (anc k) ψ) (h : ParDep B ψ)
    (m : ℕ → Bool) : ∀ N, ParDep B (evolve (reps dq anc N) (fun _ _ => false) m ψ)
  | 0 => by simpa [reps, evolve] using h
  | N + 1 => by
    simp only [reps, roundSteps]
    rw [evolve_append, evolve_round _ (nodup_ords_map hdq)]
    have hfr := Fresh.evolve (avoids_reps dq anc hanc hinj le_rfl) m (hfresh N)
    have hpd := parDep_reps dq hdq anc hanc hinj hB hancB hfresh h m N
    rcases hB with hB | hB
    · have haS : anc N ∉ ((ords β n).map dq).toFinset := by
        simp only [List.mem_toFinset, List.mem_map, not_exists, not_and]
        exact fun p _ => hanc N p
      exact ParDep.round hB haS hfr hpd _
    · exact ParDep.round_disjoint hB (hancB N) hpd _

/-! ### Transversal measurements -/

/-- The transversal measurement of `X` on the qubits `qs`. -/
def transSteps (qs : List Q) : List (Step Q) := qs.map .measX

/-- The state is an `X` eigenstate of qubit `q` with eigenvalue `(-1)^b`. -/
def Eig (q : Q) (b : Bool) (φ : Vec Q) : Prop := ∀ x, φ (flipAt q x) = F2.boolSign ℂ b * φ x

omit [Fintype Q] in
theorem Eig.projX {q : Q} {b : Bool} {φ : Vec Q} (h : Eig q b φ) (q' : Q) (c : Bool) :
    Eig q b (DiagCirc.projX q' c φ) := by
  intro x
  have hcomm : flipAt q' (flipAt q x) = flipAt q (flipAt q' x) := by
    by_cases hqq : q' = q
    · rw [hqq]
    · funext q''
      simp only [flipAt, Function.update_apply]
      split_ifs <;> simp_all
  simp only [DiagCirc.projX, hcomm, h x, h (flipAt q' x)]
  ring

omit [Fintype Q] in
theorem eig_projX (q : Q) (b : Bool) (φ : Vec Q) : Eig q b (projX q b φ) :=
  fun x => projX_flipAt q b φ x

omit [Fintype Q] in
/-- **Different outcomes on two qubits of a block in the code space annihilate the state.** -/
theorem projX_eq_zero_of_eig {B : Finset Q} {φ : Vec Q} (hp : ParDep B φ) {q q' : Q}
    (hq : q ∈ B) (hq' : q' ∈ B) {b b' : Bool} (he : Eig q b φ) (hbb : b ≠ b') :
    projX q' b' φ = 0 := by
  funext x
  have h1 : φ (flipAt q' x) = φ (flipAt q x) := by
    refine hp _ _ (fun q'' hq'' => ?_) (by rw [par_flipAt_of_mem hq', par_flipAt_of_mem hq])
    rw [flipAt_of_ne (ne_of_mem_of_not_mem hq' hq'').symm,
      flipAt_of_ne (ne_of_mem_of_not_mem hq hq'').symm]
  simp only [projX, Pi.zero_apply, h1, he x]
  cases b <;> cases b' <;> simp_all [F2.boolSign]

/-- **A transversal measurement of a block in the code space has equal outcomes** in the ideal
circuit: if the run does not vanish, every outcome equals the first. -/
theorem ideal_trans_eq {B : Finset Q} (q₀ : Q) (hq₀ : q₀ ∈ B) :
    ∀ (qs : List Q), (∀ q ∈ qs, q ∈ B) → ∀ (b₀ : Bool) (m : ℕ → Bool) {φ : Vec Q},
      ParDep B φ → Eig q₀ b₀ φ →
        evolve (transSteps qs) (fun _ _ => false) m φ ≠ 0 → ∀ i < qs.length, m i = b₀
  | [], _, _, _, _, _, _, _, _, hi => by simp at hi
  | q :: qs, hqs, b₀, m, φ, hp, he, hne, i, hi => by
    simp only [transSteps, List.map_cons, evolve, zpat_false, stepOp] at hne
    have hqB : q ∈ B := hqs q (List.mem_cons_self ..)
    by_cases hm0 : m 0 = b₀
    · cases i with
      | zero => exact hm0
      | succ i =>
        exact ideal_trans_eq q₀ hq₀ qs (fun q' h => hqs q' (List.mem_cons_of_mem _ h)) b₀
          (fun k => m (k + 1)) (hp.projX hqB _) (he.projX q _) hne i (by simpa using hi)
    · exfalso
      apply hne
      rw [projX_eq_zero_of_eig hp hq₀ hqB he (Ne.symm hm0), evolve_zero]

end DiagCirc
