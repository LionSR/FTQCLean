/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Array.Readout
import FTQCLean.Clifford.HierarchyLevels
import FTQCLean.FT.ConstantOverhead.CircuitLaw.ExtractionCircuit

/-!
# Physical implementation of a layer of controlled-NOT gates

The two Raman pulses are on the targets of the matching. The calculation is on the actual
branch matrix of the emitted flat circuit, in the same basis as the CSS extraction theorem.
-/

open Finset Matrix ConstantOverheadCSS

namespace AtomArray.Transport

variable {A : Type} [Fintype A] [DecidableEq A] {t u : ℕ} {F ticks : ℕ → ℕ}
  {params : Params} {ps : List (A × A)}

/-- The zero-record Kraus matrix. When no measurements occur this is the sole matrix. -/
noncomputable def zeroOp (m : FlatCircuit A) : Matrix (A → F2) (A → F2) ℂ :=
  m.branchOp 0

theorem zeroOp_append (m n : FlatCircuit A) : zeroOp (m ++ n) = zeroOp n * zeroOp m :=
  FlatCircuit.branchOp_append _ _ 0

theorem zeroOp_gate (g : CliffordGate A) (m : FlatCircuit A) :
    zeroOp (.gate g :: m) = zeroOp m * g.toMatrix := by
  rw [zeroOp, FlatCircuit.branchOp]
  rfl

theorem zeroOp_nil : zeroOp ([] : FlatCircuit A) = 1 := rfl

omit [Fintype A] [DecidableEq A] in
theorem numMeas_hadamards (qs : List A) : (hadamards qs).numMeas = 0 := by
  induction qs <;> simp_all [hadamards]

/-- Time allowance for targeting both Raman pulses and routing the matching. -/
def layerTime (params : Params) (t : ℕ) (ticks : ℕ → ℕ) : ℕ :=
  48 * (∑ j ∈ range (t + 1), ticks j) + 2 * ticks 0 + params.tRydberg + 2 * params.tRaman

/-- Conjugate a CZ matching by a Hadamard layer on its targets. -/
def controlled (ps : List (A × A)) : FlatCircuit A :=
  hadamards (ps.map Prod.snd) ++ emitRydberg ps ++ hadamards (ps.map Prod.snd)

omit [Fintype A] in
theorem numMeas_controlled (ps : List (A × A)) : (controlled ps).numMeas = 0 := by
  have h : (emitRydberg ps).numMeas = 0 := by
    induction ps with
    | nil => rfl
    | cons e ps ih =>
      simp only [emitRydberg, List.filterMap_cons] at *
      split_ifs <;> exact ih
  simp [controlled, FlatCircuit.numMeas_append, numMeas_hadamards, h]

/-- At most three nonempty moments, even when the routing uses many moves. -/
theorem GridSpec.pulsed_controlled (h : GridSpec params t u F ticks) {W : Finset Point}
    (hW : square 0 (3 * 2 ^ (t + 1)) ⊆ W) (p : A ↪ Slot (t + 1))
    (hN : Fintype.card A ≤ 4 ^ t) (hd : (ps.flatMap fun e ↦ [e.1, e.2]).Nodup) :
    Pulsed params u F W (centre p) (centre p) (Transport.controlled ps)
      (48 * (t + 1) + 5) (layerTime params t ticks) 3 := by
  have hs : (ps.map Prod.snd).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine (flatMap_pairs_nodup_props hd).2.imp fun {e f} h he ↦ ?_
    exact disjoint_left.mp h (show e.2 ∈ ({e.1, e.2} : Finset A) by simp) (by rw [he]; simp)
  have hh := Implements.hadamards (params := params) (u := u) (F := F)
    (fun i ↦ hW (centre_mem p i)) hs
  have hc := h.pulsed_matching hW p hN hd
  exact ((hh.pulsed.append hc).append hh.pulsed).mono (by omega)
    (by unfold layerTime; omega) le_rfl

theorem GridSpec.controlled (h : GridSpec params t u F ticks) {W : Finset Point}
    (hW : square 0 (3 * 2 ^ (t + 1)) ⊆ W) (p : A ↪ Slot (t + 1))
    (hN : Fintype.card A ≤ 4 ^ t) (hd : (ps.flatMap fun e ↦ [e.1, e.2]).Nodup) :
    Implements params u F W (centre p) (centre p) (Transport.controlled ps)
      (48 * (t + 1) + 5) (layerTime params t ticks) :=
  (h.pulsed_controlled hW p hN hd).implements

private theorem supported {U : Finset A}
    (hu : ∀ e ∈ ps, e.1 ∈ U ∧ e.2 ∈ U) :
    (zeroOp (hadamards (ps.map Prod.snd))).IsSupportedOn U ∧
    (zeroOp (emitRydberg ps)).IsSupportedOn U := by
  induction ps with
  | nil => exact ⟨isSupportedOn_one _, isSupportedOn_one _⟩
  | cons e ps ih =>
    obtain ⟨hh, hr⟩ := ih fun f hf ↦ hu f (List.mem_cons_of_mem e hf)
    obtain ⟨ha, hb⟩ := hu e List.mem_cons_self
    constructor
    · change (zeroOp (.gate (.H e.2) :: hadamards (ps.map Prod.snd))).IsSupportedOn U
      rw [zeroOp_gate]
      exact hh.mul ((CliffordGate.H e.2).isSupportedOn_toMatrix.mono (by simpa using hb))
    · simp only [emitRydberg, List.filterMap_cons]
      split_ifs with he
      · simp only [zeroOp_gate]
        exact hr.mul ((CliffordGate.CZ _ _ he).isSupportedOn_toMatrix.mono
          (by simp [insert_subset_iff, ha, hb]))
      · exact hr

private theorem controlled_cons {a b : A}
    (hd : (((a, b) :: ps).flatMap fun e ↦ [e.1, e.2]).Nodup) :
    zeroOp (controlled ((a, b) :: ps)) = zeroOp (controlled ps) * Clifford.cnot a b := by
  obtain ⟨hne, hw⟩ := flatMap_pairs_nodup_props hd
  have hab : a ≠ b := hne _ List.mem_cons_self
  obtain ⟨ht, _⟩ := List.pairwise_cons.mp hw
  obtain ⟨hh, hr⟩ := supported (ps := ps) (U := ({a, b} : Finset A)ᶜ) (by
    intro f hf
    have h := ht f hf
    exact ⟨mem_compl.mpr (fun hx ↦ disjoint_left.mp h hx (by simp)),
      mem_compl.mpr (fun hx ↦ disjoint_left.mp h hx (by simp))⟩)
  have hH : (Clifford.hadamard b).IsSupportedOn {a, b} :=
    (CliffordGate.H b).isSupportedOn_toMatrix.mono (by simp)
  have hZ : (Clifford.cz a b).IsSupportedOn {a, b} :=
    (CliffordGate.CZ a b hab).isSupportedOn_toMatrix
  have h₁ : Commute (Clifford.hadamard b) (zeroOp (emitRydberg ps)) :=
    hH.commute_of_disjoint hr disjoint_compl_right
  have h₂ : Commute (Clifford.cz a b) (zeroOp (hadamards (ps.map Prod.snd))) :=
    hZ.commute_of_disjoint hh disjoint_compl_right
  have h₃ : Commute (Clifford.hadamard b) (zeroOp (hadamards (ps.map Prod.snd))) :=
    hH.commute_of_disjoint hh disjoint_compl_right
  have hc : Clifford.hadamard b * (Clifford.cz a b * Clifford.hadamard b) =
      Clifford.cnot a b := by
    rw [Clifford.cz_eq _ _ hab, Matrix.mul_assoc _ (Clifford.hadamard b),
      Clifford.hadamard_mul_self, Matrix.mul_one, ← Matrix.mul_assoc,
      Clifford.hadamard_mul_self, Matrix.one_mul]
  have he : emitRydberg ((a, b) :: ps) = .gate (.CZ a b hab) :: emitRydberg ps := by
    simp [emitRydberg, hab]
  have hm : hadamards (((a, b) :: ps).map Prod.snd) =
      .gate (.H b) :: hadamards (ps.map Prod.snd) := rfl
  simp only [controlled, zeroOp_append, he, hm, zeroOp_gate, CliffordGate.toMatrix, mul_assoc]
  rw [h₁.left_comm, h₂.left_comm, h₃.left_comm, hc]

/-- **Matrix semantics of a complete physical matching.** The pullback is the fold used
by the existing extraction circuit. -/
theorem zeroOp_controlled (hd : (ps.flatMap fun e ↦ [e.1, e.2]).Nodup)
    (ψ : (A → F2) → ℂ) (s : A → F2) :
    (zeroOp (controlled ps) *ᵥ ψ) s = ψ (ps.foldr cxMap s) := by
  induction ps generalizing ψ s with
  | nil => exact congrFun (Matrix.one_mulVec ψ) s
  | cons e ps ih =>
    rcases e with ⟨a, b⟩
    have hab : a ≠ b := (flatMap_pairs_nodup_props hd).1 _ List.mem_cons_self
    rw [controlled_cons hd, ← mulVec_mulVec, ih (List.nodup_append.mp hd).2.1,
      Clifford.cnot_mulVec_apply hab, List.foldr_cons]
    congr 1
    funext i
    by_cases hi : i = b <;> simp [hi, cxMap]

end AtomArray.Transport
